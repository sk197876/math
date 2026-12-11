(** Federer (1969), 5.2.3, p. 536: a uniform difference of
    class-one tests with a common compact support has a
    small L² norm, with the actual square-root mass factor. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import InnerProductUP InnerNorm InnerMetric ScalarInnerProduct
  PartialFunctionUP PartialFunctionBasic PartialNormPower PartialZeroExtension
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableTotalBasic MeasurableZeroExtension
  MeasureIntegralUP MeasureIntegralGraphEquivalence FiniteMeasureBoundedNorm
  RealPower RealPowerContinuity RealPowerNaturalHausdorff ExtendedPositivePower
  EllipticL2 EllipticL2Domination EllipticRestrictedL2.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_l2_uniform_finite_support_bound]:
    the compact support and uniform convergence used to
    regularize the tests of Federer 5.2.3, p. 536. *)
Theorem elliptic_l2_uniform_finite_support_bound (R : realType) (X : choiceType)
    (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B)
    (mu : set X -> \bar R) (hm : is_measure mu) (S : set X) (m eps : R)
    (f : partial_function X (inner_metric_space hB)) :
  measure_measurable mu S -> mu S=m%:E -> 0<eps ->
  is_measure_measurable_function mu f ->
  (forall x v, partial_function_graph f x v -> S x -> inner_norm hB v <= eps) ->
  measure_almost_everywhere mu [set x | forall v, partial_function_graph f x v -> ~S x -> v=0] ->
  exists a : R, elliptic_l2_norm mu f=a%:E /\ 0<=a /\ a<=eps*Num.sqrt m.
Proof.
move=> hS hmS heps hf hBound hOff.
pose h := scalar_inner_productP R.
pose T := inner_metric_space h.
pose v := partial_function_total (fun _ : X => (1:T)).
pose vS := @partial_function_zero_extension X T 0 S v.
pose nu := measure_restrict mu S.
pose hn := measure_restrict_is_measure hm S.
have hm0 : 0<=m.
  by have hM := measure_nonnegative hm S; rewrite hmS lee_fin in hM.
have hmWhole : nu setT = m%:E by rewrite /nu /measure_restrict setIT.
have hv := @measurable_total_constant R X T mu hm 1.
have hvn := @measurable_total_constant R X T nu hn 1.
have hvS := @measurable_zero_extension R X T mu hm 0 S v hS hv.
have hVal : is_measure_integral nu (partial_norm_power (inner_norm h) 2%R v) m%:E.
  have hI := @finite_measure_constant_integral R X nu hn m 1 hmWhole.
  rewrite mul1r in hI.
  apply: (@measure_integral_graph_equivalent R X nu _ _ _ _ hI)=> x y.
  have hP : real_power (inner_norm h (1:T)) 2%R = 1.
    by rewrite scalar_inner_normE normr1 real_power_one_base.
  split.
  - move=> <-; exists (1:T); by split=> //; rewrite hP.
  - move=> [a [ha <-]].
    change ((1:T)=a) in ha.
    by rewrite -ha hP.
have hValNorm := @elliptic_l2_norm_of_integral R X nu R^o
  (fun a b : R => a*b) h v m%:E hn hvn hVal.
have hPow := @real_power_square_half R (Num.sqrt m) 1 (sqrtr_ge0 m) ltr01.
rewrite (sqr_sqrtr hm0) mul1r (real_power_one_exponent (sqrtr_ge0 m)) in hPow.
change (@elliptic_l2_norm R X nu R^o (fun a b : R=>a*b) h v =
  (real_power m (2:R)^-1)%:E) in hValNorm.
rewrite hPow in hValNorm.
have hvEq := @elliptic_l2_norm_zero_extension R X R^o (fun a b : R => a*b) h
  mu hm S v hS hv.
rewrite hValNorm in hvEq.
apply: (@elliptic_l2_domination_finite R X V R^o B (fun a b : R=>a*b)
  hB h mu hm f vS eps (Num.sqrt m) heps hf hvS hvEq).
have hDom := measure_almost_everywhere_and hm (measurable_function_domain hf) hOff.
apply: (measure_almost_everywhere_mono hm _ hDom).
move=> x [[a ha] hZero]; case: (pselect (S x))=> hx.
- exists a,(1:T); split=> //; split.
  + apply/partial_function_zero_extension_graph; left; by split.
  + by rewrite scalar_inner_normE normr1 mulr1; exact: hBound x a ha hx.
exists a,(0:T); split=> //; split.
- apply/partial_function_zero_extension_graph; right; by split.
- by rewrite (hZero a ha hx) !inner_norm0 mulr0.
Qed.
