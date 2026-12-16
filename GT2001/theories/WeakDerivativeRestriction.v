(** Gilbarg and Trudinger (2001), §7.3, p. 149, equation (7.16).
    The weak derivative restricts to an open subdomain. Extend its
    compactly supported tests by zero and commute their derivatives
    with that extension. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions FiniteCoordinates
  HilbertFormCompactness RealNormUP NormMetric InnerNorm InnerMetric NormDifferentialUP RealMetricBackground
  Distributions SmoothTestEvaluation TestZeroExtensionSealed TestZeroExtensionLaws TestZeroExtensionDirectional
  DistributionDirectionalDerivative DistributionIteratedDerivative SymmetricMultiIndices SymmetricMonomialTuples
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral RestrictedFunctionMeasurability
  SummableRealFunctionUP RealSubsetIntegralGraph.
From GT2001 Require Import WeakDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakDerivativeRestriction.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm IP).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation X := (inner_metric_space IP).
Local Notation T := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation tests U hU := (@distribution_test_space R E R^o NX abs GX GS U hU).
Local Notation test U hU := (@distribution_test_value R E R^o NX abs GX GS U hU).
Local Notation smooth U hU := (@distribution_smooth_space R E R^o NX abs GX GS U hU).
Local Notation eval U hU := (@distribution_smooth_value R E R^o NX abs GX GS U hU).
Local Notation laws U hU := (@distribution_smooth_laws R E R^o NX abs GX GS U hU).
Local Notation deriv U hU := (@distribution_smooth_derivatives R E R^o NX abs GX GS U hU).
Local Notation deriv_laws U hU := (@distribution_smooth_derivative_laws R E R^o NX abs GX GS U hU).
Local Notation Q U hU := (@distribution_test_iterated_derivative R E R^o NX abs GX GS U hU
  (smooth U hU) (eval U hU) (laws U hU) (deriv U hU) (deriv_laws U hU)).
Variables U V : set T.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x).
Hypothesis VU : V `<=` U.
Local Notation L := (@TestZeroExtension.operator R E R^o NX abs GX GS V U hU VU
  (smooth V hV) (smooth U hU) (eval V hV) (eval U hU) (laws V hV) (laws U hU)).
Local Notation hL := (@TestZeroExtension.laws R E R^o NX abs GX GS V U hU VU
  (smooth V hV) (smooth U hU) (eval V hV) (eval U hU) (laws V hV) (laws U hU)).

Theorem gt_7_3_weak_derivative_restriction k (alpha : symmetric_indices m k) (u v : E -> R) :
  @has_weak_derivative R m U hU k alpha u v -> @has_weak_derivative R m V hV k alpha u v.
Proof.
move=> [Lu Lv integrate].
have restriction : measure_restrict (measure_restrict Leb (U : set X)) (V : set X) = measure_restrict Leb (V : set X).
  apply: funext=> A; rewrite /measure_restrict setIA.
  have -> : U `&` V=V by apply/seteqP; split=> x; [by move=> []|move=> Vx; split=> //; exact: VU].
  by [].
have restrict_local f : @locally_integrable R m U f -> @locally_integrable R m V f.
  move=> [measured local]; split.
  - rewrite -restriction.
    exact: (measurable_function_for_restricted_measure (measure_restrict_is_measure LM (U : set X))
      (V : set X) measured).
  move=> K compact_K KV; exact: (local K compact_K (subset_trans KV VU)).
split; [exact: restrict_local|exact: restrict_local|].
have commute (s : seq E) (phi : tests V hV) : L (Q V hV s phi) = Q U hU s (L phi).
  elim: s=> [|e s ih]; first by rewrite /= !hom_of_linearE.
  rewrite /= -ih.
  exact: (@test_zero_extension_directional_commutes R E R^o NX abs GX GS V U hV VU
    (smooth V hV) (smooth U hU) (eval V hV) (eval U hU) (laws V hV) (laws U hU)
    (deriv V hV) (deriv U hU) (deriv_laws V hV) (deriv_laws U hU) L hL hU e (Q V hV s phi)).
have restrict_test (f : E -> R) (phi : tests V hV) c :
    is_measure_subset_integral Leb (U : set X) (real_total_integrand (fun x => f x * test U hU (L phi) x)) c ->
    is_measure_subset_integral Leb (V : set X) (real_total_integrand (fun x => f x * test V hV phi x)) c.
  move=> h.
  pose g x := f x * test V hV phi x.
  have off x : ~ V x -> g x=0.
    move=> hx; have zero : test V hV phi x = 0 := smooth_test_value_outside (laws V hV) phi hx.
    by rewrite /g zero mulr0.
  have on x : U x -> g x=f x*test U hU (L phi) x.
    move=> _.
    have same : test U hU (L phi) x = test V hV phi x := test_zero_extension_value hL phi x.
    by rewrite /g same.
  have outside x : ~ U x -> g x=0.
    by move=> not_U; apply: off=> Vx; exact (not_U (@VU x Vx)).
  have whole := (@real_subset_integral_total R X Leb (U : set X) _ g c on outside).1 h.
  exact: (@real_subset_integral_total R X Leb (V : set X) g g c (fun _ _ => erefl _) off).2 whole.
move=> phi.
pose directions := symmetric_monomial_tuple (@coordinate_basis R m) alpha.
have [a [integral_u integral_v]] := integrate (L phi).
exists a; split; last exact: restrict_test integral_v.
change (is_measure_subset_integral Leb (V : set X)
  (real_total_integrand (fun x => u x*test V hV (Q V hV directions phi) x)) a%:E).
apply: restrict_test.
by rewrite commute.
Qed.

End WeakDerivativeRestriction.
