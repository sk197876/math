(** Gilbarg and Trudinger (2001), section 7.5, (7.22), p. 153.
    The order-zero derivative in the Sobolev norm represents the
    original function. The empty multiindex differentiates neither
    the density nor the test function. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  EuclideanLebesgueDimensions HilbertFormCompactness RealNormUP NormMetric
  LocalUniquenessExample NormDifferentialUP Distributions PartialFunctionBasic
  SymmetricMultiIndices SymmetricMonomialTuples Hom FiniteCoordinates DistributionIteratedDerivative
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP MeasurableFunctionUP TotalScalarLpUP.
From GT2001 Require Import WeakDerivative.
From GT2001 Require Import WeakDerivativeUniqueness SobolevDerivativeUniqueness.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrderZero.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation XT := (real_norm_metric_space GX).
Local Notation ST := (real_norm_metric_space GS).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb U).
Local Notation ex := (@coordinate_basis R n).
Variable a : symmetric_indices n 0.

Lemma gt_7_22_order_zero_test (u v : X -> R) :
  @has_weak_derivative R n U hU 0 a u v -> @has_weak_derivative R n U hU 0 a u u.
Proof.
move=> [hu _ hTest]; split=> // theta.
have [b [hb _]] := hTest theta.
have e : (symmetric_monomial_tuple ex a : seq X) = [::].
  apply/eqP.
  by rewrite -size_eq0 size_tuple.
exists b; split=> //.
rewrite e in hb.
by rewrite expr0 mul1r.
Qed.

Theorem gt_7_22_order_zero_density (u v : X -> R) B :
  measure_measurable Leb U -> @has_weak_derivative R n U hU 0 a u v ->
  is_measure_measurable_function Leb (partial_function_total (fun x : XT => (v x-u x : ST))) ->
  is_measure_integral Leb (real_total_integrand (fun x => `|v x-u x|)) B%:E ->
  measure_almost_everywhere mu [set x : XT | v x = u x].
Proof.
move=> hUM hv hMeas hInt.
exact: (@gt_7_3_weak_derivative_unique_summable R n 0 U hU hUM a u v u B
  hv (gt_7_22_order_zero_test hv) hMeas hInt).
Qed.
Corollary gt_7_22_order_zero_lp (u v : X -> R) (p mass : R) :
  measure_measurable Leb U -> 1 < p -> 0 <= mass -> mu setT = mass%:E ->
  @has_weak_derivative R n U hU 0 a u v ->
  total_scalar_lp mu p%:E u -> total_scalar_lp mu p%:E v ->
  measure_almost_everywhere mu [set x : XT | v x = u x].
Proof.
move=> hUM hp hmass hm hv hu hV.
exact: (@gt_7_22_weak_derivative_unique_lp R n 0 U hU hUM p mass a u v u
  hp hmass hm hv (gt_7_22_order_zero_test hv) hV hu).
Qed.
End OrderZero.
