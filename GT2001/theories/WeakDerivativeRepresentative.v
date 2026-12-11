(** Gilbarg and Trudinger (2001), §7.3, (7.16), p. 149.
    Replacing the derivative by an almost-everywhere equal
    locally integrable representative preserves the test identity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  Distributions SymmetricMultiIndices
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic RestrictedIntegralIdentity SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakDerivativeRepresentative.
Variables (R : realType) (n i : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hMeas : measure_measurable Leb U.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).

Theorem gt_7_16_weak_derivative_change_representative (a : symmetric_indices n i)
    (u v w : X -> R) :
  @has_weak_derivative R n U hU i a u v ->
  @locally_integrable R n U w ->
  measure_almost_everywhere mu [set x : XT | v x=w x] ->
  @has_weak_derivative R n U hU i a u w.
Proof.
move=> [hu _ hTest] hw hEq; split=> // theta.
have [b [hb hv]] := hTest theta.
exists b; split; first exact hb.
have hR := (@restricted_integral_zero_extension_iff R XT Leb hLeb U _ _ hMeas).2 hv.
apply: (@restricted_integral_zero_extension_iff R XT Leb hLeb U _ _ hMeas).1.
apply: (@measure_integral_almost_equal R XT mu hm _ _ _ hR).
apply: (@measure_almost_everywhere_mono R XT mu hm _ _ _ hEq)=> x hx.
exists (v x * distribution_test_value theta x)%:E.
change (v x=w x) in hx.
by rewrite !real_total_integrand_graph hx.
Qed.
End WeakDerivativeRepresentative.
