(** Federer (1969), 4.1.28, p. 386:
    use the original Hausdorff density as
    a total field equal to zero
    off its measurable carrier. The measurable
    and integral transports are precisely the
    earlier restriction laws of 2.5.10,
    p. 101. No common compact carrier
    is required for these L1 fields. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading CurrentCoefficientNorms
  CurrentMeasurableProductCoefficients CurrentCarriedAmbientDensityVariation
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialZeroExtensionLaws
  MeasurableFunctionUP MeasurableGraphEquivalence RestrictedFunctionMeasurability
  MeasureUP MeasureRestriction MeasureLpMembershipUP MeasureIntegralUP
  SummableRealFunctionUP RestrictedTotalLone TotalScalarCutoff
  TotalVectorNormIntegrability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section TotalCarrierField.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable B : set X.
Hypothesis hB : measure_measurable mu B.
Variable g : X -> V.

(** Source for [current_carrier_total_field]: the
    original measurable zero extensions η_j in
    4.1.28, p. 386. Every integral
    of an expression vanishing at the
    zero vector has the same original
    value after this transport, including the
    mass and all original test pairings. *)
Theorem current_carrier_total_field :
  is_measure_lp_function (measure_restrict mu B) 1%R
    (partial_function_total (fun x => (g x : real_norm_metric_space hVN))) ->
  exists f : X -> V,
    (forall x, B x -> f x = g x) /\
    (forall x, ~B x -> f x = 0) /\
    is_measure_lp_function mu 1%R
      (partial_function_total (fun x => (f x : real_norm_metric_space hVN))) /\
    forall k : X -> V -> R, (forall x, k x 0 = 0) -> forall a : \bar R,
      (is_measure_integral (measure_restrict mu B)
        (real_total_integrand (fun x => k x (g x))) a <->
       is_measure_integral mu (real_total_integrand (fun x => k x (f x))) a).
Proof.
move=> hLp.
pose f := fun x => if pselect (B x) then g x else 0%R.
have hOn x : B x -> f x = g x by move=> h; rewrite /f; case: pselect.
have hOff x : ~B x -> f x = 0 by move=> h; rewrite /f; case: pselect.
have hTransport (k : X -> V -> R) (hZero : forall x, k x 0 = 0) a :
    is_measure_integral (measure_restrict mu B)
      (real_total_integrand (fun x => k x (g x))) a <->
    is_measure_integral mu (real_total_integrand (fun x => k x (f x))) a.
  have hCutoff : total_scalar_cutoff B (fun x => k x (g x)) =
      (fun x => k x (f x)).
    apply: funext => x; case: (pselect (B x)) => hx.
    - by rewrite (total_scalar_cutoff_on _ hx) (hOn x hx).
    - by rewrite (total_scalar_cutoff_off _ hx) (hOff x hx) hZero.
  by rewrite (@restricted_real_integral_cutoff_iff R X mu hMu B _ a hB) hCutoff.
have hMeasZero := @restricted_measurable_zero_extension R X
  (real_norm_metric_space hVN) mu hMu 0 B
  (partial_function_total (fun x => (g x : real_norm_metric_space hVN))) hB hLp.2.1.1.
have hMeas : is_measure_measurable_function mu
    (partial_function_total (fun x => (f x : real_norm_metric_space hVN))).
  apply: (measurable_function_graph_equivalent _ hMeasZero) => x v.
  case: (pselect (B x)) => hx.
  - rewrite (@partial_function_zero_extension_on X (real_norm_metric_space hVN)
      0 B _ x v hx).
    change (g x=v <-> f x=v); by rewrite hOn.
  - rewrite (@partial_function_zero_extension_off X (real_norm_metric_space hVN)
      0 B _ x v hx).
    change (v=0 <-> f x=v); rewrite hOff //; by split=> ->.
have hRestricted := measure_restrict_is_measure hMu B.
have [b hNorm] := @current_total_lone_mass_summable R h2 n m
  (measure_restrict mu B) hRestricted g hLp.
have hZeroNorm (x : X) : VN (0 : V) = 0 := real_seminorm_zero hVN.1.
have hNormFull := (hTransport (fun _ v => VN v) hZeroNorm b%:E).1 hNorm.
have hFLp := @total_vector_lone_from_norm_integral R X V VN hVN mu hMu f b
  (@current_vector_coefficient_separable R h2 n m) hMeas hNormFull.
exists f; split; first exact: hOn.
split; first exact: hOff.
split; first exact: hFLp.
exact: hTransport.
Qed.
End TotalCarrierField.
