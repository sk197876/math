(** Federer (1969), 4.1.28, p. 386:
    compare actual original-open density currents
    by the full raw L1 distance.
    Ambient Hausdorff measure need not be
    locally finite and no common compact
    support of the densities is required. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingPairing CurrentCoefficientNorms
  CurrentSpaces CurrentMassSealed CurrentDensityUP CurrentDensitySealed
  CurrentOpenRestriction CurrentOpenTotalDensityArithmetic CurrentTotalDensityMassBound
  CurrentSummableDensityLocal PartialFunctionUP PartialFunctionBasic
  MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableFieldSealed SummableFieldLaws SummableFieldIntegral SummableFieldPrefixMetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section SummableDensityComparison.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Variable gamma : set X -> \bar R.
Hypothesis hGamma : is_measure gamma.
Local Notation W := (@SummableField.space R XT V VN hVN gamma hGamma).
Local Notation value := (@summable_field_value R XT V VN hVN gamma hGamma).
Local Notation size := (@summable_field_size R XT V VN hVN gamma hGamma).
Local Notation density_action := (@current_open_total_density_action R h2 n m U hU gamma).

(** Source for [full_summable_density_current_exists]:
    the previously specified density current applies
    to a full L1 field without
    a compact carrier, supporting the series
    of 4.1.28, p. 386. Its existence
    adds no new current operation or
    ambient Radon hypothesis. *)
Lemma full_summable_density_current_exists
    (hBorel : @is_current_density_borel_measure R n gamma) (w : W) :
  exists T : C, density_action (value w) T.
Proof.
have hMeas := @summable_field_measurable R XT V VN hVN gamma hGamma w.
have hNorm := @summable_field_size_integral R XT V VN hVN gamma hGamma w.
have hField := @current_summable_density_locally_integrable R h2 n m gamma hGamma
  hBorel (value w) (size w) hMeas.1 hNorm.
pose Q := @CurrentDensity.value R h2 n m gamma hGamma hBorel (value w) hField.
exists (@current_open_restriction R h2 n m U (fun _ => True) hU
  (fun x (_ : True) => norm_full_domain_interior NX x) (fun _ _ => Logic.I) Q).
exact: (@current_open_total_density_restriction R h2 n m U hU gamma (value w) Q
  (@CurrentDensity.laws R h2 n m gamma hGamma hBorel (value w) hField)).
Qed.

(** Source for [full_summable_density_difference_mass]:
    the actual original-open currents have mass
    distance bounded by the exact raw
    L1 distance, supporting 4.1.28, p. 386.
    Neither current needs an additional representation
    witness or a common support bound. *)
Lemma full_summable_density_difference_mass (u v : W) (T S : C) :
  density_action (value u) T -> density_action (value v) S ->
  (M ((T-S)%R)<=(size ((u-v)%R))%:E)%E.
Proof.
move=> hT hS.
have hAction := @current_open_total_density_difference R h2 n m U hU gamma hGamma
  (value u) (value v) T S hT hS.
have hExactAction : density_action (value (u-v)) (T-S).
  rewrite (@full_summable_field_value_subtract R XT V VN hVN gamma hGamma u v).
  exact: hAction.
exact: (@current_total_density_mass_bound R h2 n m U hU gamma hGamma
  (value (u-v)) (T-S) (size (u-v))%:E
  (@summable_field_size_integral R XT V VN hVN gamma hGamma (u-v)) hExactAction).
Qed.
End SummableDensityComparison.
