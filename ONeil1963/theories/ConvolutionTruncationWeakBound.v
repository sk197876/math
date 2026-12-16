(** O'Neil (1963), Lemma 1.4 and Theorem 2.6. For an order-one
    kernel the bounded and integrable pieces give the weak estimate
    at first input exponent one. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  NonnegativeIntegralSetBound PartialFunctionUP PartialFunctionBasic ExtendedRealOrderTopology SummableRealFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasureNullModification RealPower RealPowerContinuity RealPowerPositiveBaseIterate RealPowerSuccessor.
From ONeil1963 Require Import DistributionRearrangement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionTruncationWeakBound.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (h : X -> R).

Local Lemma split_distribution (t w : R) (a b : X -> R) :
  is_measure mu -> 0 < t -> (forall x, 0 <= h x) -> (forall x, 0 <= a x) ->
  measure_almost_everywhere mu [set x | h x <= a x+b x /\ b x <= t] ->
  is_measure_integral mu (real_total_integrand a) w%:E ->
  (((t%:E)*oneil_1_2_distribution mu h (2*t)) <= w%:E)%E.
Proof.
move=> measure_mu t0 h0 a0 comparison value.
pose E := [set x | h x <= a x+b x /\ b x <= t].
pose D := [set x | 2*t < `|h x|].
have unchanged : mu D = mu (D `&` E).
  apply: (@measure_null_modification_value R X mu measure_mu _ _ (~` E) comparison)=> x not_bad.
  have Ex : E x by apply: contrapT=> absent; exact: not_bad absent.
  by split=> [Dx|[]].
rewrite /oneil_1_2_distribution -/D unchanged.
pose f x := ((a x)%:E : extended_real_line R).
have I := @measure_integral_graph_equivalent R X mu _ (partial_function_total f) _
  (fun x y => real_total_integrand_graph a x y) value.
apply: (@nonnegative_integral_arbitrary_set_bound R X mu measure_mu f _ t w%:E _ t0 _ I).
- by move=> x; rewrite /f lee_fin.
move=> x [high [h_le b_le]]; rewrite /f lee_fin.
have hp : 2*t < h x by move: high; rewrite /D /mkset (ger0_norm (h0 x)).
have compare := lt_le_trans hp (le_trans h_le (lerD (lexx _) b_le)).
have sum : (2:R)*t = t+t by ring.
by apply: ltW; move: compare; rewrite sum ltrD2r.
Qed.

Theorem oneil_order_one_convolution_weak_bound_almost (m : nat) (M K : R) :
  (1 < m)%N -> is_measure mu -> 0 < M -> 0 <= K -> (forall x, 0 <= h x) ->
  (forall r, 0 < r -> exists (a b : X -> R) (w : R),
    (forall x, 0 <= a x) /\
    measure_almost_everywhere mu [set x | h x <= a x+b x /\ b x <= M*real_power r (1-m%:R)] /\
    is_measure_integral mu (real_total_integrand a) w%:E /\ w <= K*M*r) ->
  forall t, 0 < t ->
    (oneil_1_2_distribution mu h (2*t) <= (K*real_power (M/t) (m%:R/(m%:R-1)))%:E)%E.
Proof.
move=> m1 measure_mu M0 K0 h0 decompose t t0.
pose d := (m%:R-1 : R).
have d0 : 0 < d by rewrite /d subr_gt0 ltr1n.
have d_neq := lt0r_neq0 d0.
have ratio0 : 0 < M/t := divr_gt0 M0 t0.
pose r := real_power (M/t) d^-1.
have r0 : 0 < r := real_power_strictly_positive _ ratio0.
have exp_eq : (1-m%:R : R) = -d by rewrite /d opprB.
have near_r : M*real_power r (1-m%:R) = t.
  rewrite exp_eq (@real_power_negative_exponent R r d r0) /r
    (@real_power_positive_base_iterate R (M/t) d^-1 d ratio0) (mulVf d_neq)
    (@real_power_one_exponent R (M/t) (ltW ratio0)).
  by field; rewrite ?gt_eqF.
have [a [b [w [a0 [pointwise [value w_cap]]]]]] := decompose r r0.
rewrite near_r in pointwise.
have weak := @split_distribution t w a b measure_mu t0 h0 a0 pointwise value.
have scale_eq : K*M*r = t*(K*real_power (M/t) (m%:R/d)).
  have split_exp : (m%:R/d : R) = 1+d^-1.
    rewrite /d; field; exact: d_neq.
  rewrite split_exp (@real_power_add_exponents_positive R (M/t) 1 d^-1 ratio0)
    (@real_power_one_exponent R (M/t) (ltW ratio0)) -/r.
  have cancel : t*(K*(M/t*r)) = (t*t^-1)*(K*M*r) by ring.
  by rewrite cancel mulfV ?gt_eqF // mul1r.
have comparison : (w%:E <= t%:E*(K*real_power (M/t) (m%:R/d))%:E)%E.
  by rewrite -EFinM lee_fin -scale_eq.
have bound := le_trans weak comparison.
have tE : (0 < t%:E)%E by rewrite lte_fin.
have finite_t : t%:E \is a fin_num by [].
by rewrite (lee_pmul2l finite_t tE) in bound.
Qed.

Theorem oneil_order_one_convolution_weak_bound (m : nat) (M K : R) :
  (1 < m)%N -> is_measure mu -> 0 < M -> 0 <= K ->
  (forall r, 0 < r -> exists (a b : X -> R) (w : R),
    (forall x, 0 <= h x /\ h x <= a x+b x) /\ (forall x, 0 <= a x) /\
    (forall x, b x <= M*real_power r (1-m%:R)) /\
    is_measure_integral mu (real_total_integrand a) w%:E /\ w <= K*M*r) ->
  forall t, 0 < t ->
    (oneil_1_2_distribution mu h (2*t) <= (K*real_power (M/t) (m%:R/(m%:R-1)))%:E)%E.
Proof.
move=> m1 measure_mu M0 K0 decompose.
have [a [b [w [at_one _]]]] := decompose 1 ltr01.
apply: (@oneil_order_one_convolution_weak_bound_almost m M K m1 measure_mu M0 K0 (fun x => (at_one x).1)).
move=> r r0; have [near [far [total [pointwise [near0 [cap [value bound]]]]]]] := decompose r r0.
exists near, far, total; split; first exact near0.
split; last by split.
apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> x _.
by split; [exact: (pointwise x).2|exact: cap].
Qed.

End ConvolutionTruncationWeakBound.
