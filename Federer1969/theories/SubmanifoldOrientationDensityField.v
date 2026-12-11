(** Federer (1969), 4.1.31(1), p. 389:
    the original continuous unit orienting
    field is weakly measurable and locally
    mass integrable for the actual Hausdorff
    carrier measure on U. Use the
    earlier zero-extension, norm/weak topology,
    compact integral and Radon trace laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerOwnNormTopology ExteriorGrading CurrentCoefficientNorms
  CurrentDomain CurrentDensityNormMeasurable OpenCurrentDensityUP
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationExtension SubmanifoldOrientationMeasure
  HausdorffMeasure MeasureUP MeasureRestriction
  PartialFunctionBasic MeasurableFunctionUP RestrictedFunctionMeasurability
  OpenSubspaceMeasure
  OpenSubspaceMeasurablePullback MeasurableCompactNormIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section OrientationDensityField.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation UT := (current_domain R n U).
Local Notation H := (@hausdorff_measure R XT m).
Local Notation gamma := (measure_restrict H B).
Local Notation tau := (@open_subspace_measure R XT U gamma).

(** Source for [submanifold_orientation_density_field]:
    the analytic input for (H^m restricted
    to B) wedge zeta in 4.1.31(1),
    p. 389. Zero extension is an
    existence proof for an auxiliary field;
    the independent orientation-current definition
    retains only the original field on B. *)
Theorem submanifold_orientation_density_field (zeta : BT -> VT) :
  @is_euclidean_submanifold R n m 1 B ->
  (forall K : set XT, compact K -> K `<=` U -> (H (B `&` K) < +oo)%E) ->
  @is_submanifold_orienting_field R h2 n m B zeta ->
  exists g : X -> V,
    (forall b : BT, g (set_val b) = zeta b) /\
    (forall x, ~B x -> g x = 0) /\
    (forall x, VN (g x) <= 1) /\
    @is_locally_integrable_open_current_density R h2 n m U tau
      (fun x : UT => g (set_val x)).
Proof.
move=> hB hFinite hZeta.
have hH := @hausdorff_measure_is_measure R XT m.
have [g [hOn [hOff [hInnerMeas hUnit]]]] :=
  @submanifold_orientation_measurable_extension R h2 n m B zeta hB hZeta.
have hBound x : VN (g x) <= 1.
  case: (pselect (B x)) => hX.
  - pose b : BT := exist _ x (mem_set hX).
    have hxUnit : VN (g x) = 1 := hUnit b.
    by rewrite hxUnit.
  - rewrite (hOff x hX) (real_seminorm_zero hVN.1); exact: ler01.
have hMeasures : H = @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) m.
  apply: funext=> A; exact: inner_own_norm_hausdorff.
have hGMeas : is_measure_measurable_function H
    (partial_function_total (fun x : X => (g x : VT))) by rewrite hMeasures.
have hGamma := measure_restrict_is_measure hH B.
have hGammaMeas := @measurable_function_for_restricted_measure R X VT H hH B _ hGMeas.
have hXiMeas := @open_subspace_total_measurable_pullback R XT U gamma hGamma VT
  (fun x => (g x : VT)) hGammaMeas.
have [hTau hRadon] := @submanifold_orientation_measure_radon R n m U hU B hB hFinite.
have hField : @is_locally_integrable_open_current_density R h2 n m U tau
    (fun x : UT => g (set_val x)).
  split.
  - exact: (@current_density_weak_topology_measurable R h2 n m UT tau hTau
      (fun x : UT => g (set_val x)) hXiMeas).
  - move=> K hK.
    have hOne : (0 : R) <= 1 := ler01.
    exact (@measurable_compact_norm_integral R UT V VN hVN tau hTau hRadon
      (fun x : UT => g (set_val x)) K 1 hXiMeas hK hOne
      (fun x _ => hBound (set_val x))).
exists g; split; first exact: hOn.
split; first exact: hOff.
by split.
Qed.
End OrientationDensityField.
