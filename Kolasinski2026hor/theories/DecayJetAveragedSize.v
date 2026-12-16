(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    Uniform value and Hölder bounds for the differentiated scalar
    slots pass to their actual averages. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct ScalarInnerProduct
  InnerNorm InnerMetric RealPower HoOrderBound HolderConstant MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP ProbabilityConstantIntegral.
From MK2 Require Import DecayJetAveragedBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetAveragedSize.
Variables (R : realType) (m : nat) (T : choiceType).
Local Notation X := (R_n R m).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm IP).
Local Notation SP := (scalar_inner_productP R).
Variables (mu : set T -> \bar R) (I : set T) (K : set X) (s delta : R).
Variables (p : X -> T -> R^o) (f : X -> R^o).

Theorem mk2_10_5_average_size_bound (B : R) :
  is_measure mu -> mu setT=(1:R)%:E -> measure_almost_everywhere mu I -> 0 < s -> 0 <= B ->
  (forall x, K x -> is_measure_integral mu (real_total_integrand (p x)) (f x)%:E) ->
  (forall t, I t -> ho_size_bound SP K s delta (fun x => p x t) B) ->
  ho_size_bound SP K s delta f (2*B).
Proof.
move=> measure_mu mass inside s0 B0 integral sizes.
pose c := real_power s delta.
have c0 : 0 < c := real_power_strictly_positive delta s0.
have zero := @probability_constant_integral R T mu measure_mu 0 mass.
have zero_integral : is_measure_integral mu (real_total_integrand (fun _ : T => 0)) 0%:E.
  by apply: (measure_integral_graph_equivalent _ zero)=> t z; rewrite real_total_integrand_graph.
exists B,(B/c); do !split=> //.
- move=> x Kx; rewrite scalar_inner_normE -[f x]subr0.
  apply: (@mk2_10_5_scalar_average_difference_bound R T mu _ _ _ _ _ measure_mu mass (integral x Kx) zero_integral).
  apply: (@measure_almost_everywhere_mono R T mu measure_mu _ _ _ inside)=> t within.
  have [a [h [a0 [a_bound [[h0 _] combined]]]]] := sizes t within.
  change (`|p x t-0| <= B).
  rewrite subr0.
  have a_le_sum : a <= a+real_power s delta*h by rewrite lerDl mulr_ge0 ?real_power_nonnegative.
  apply: le_trans _ (le_trans a_le_sum combined).
  by move: (a_bound x Kx); rewrite scalar_inner_normE.
- exact: divr_ge0 B0 (ltW c0).
- move=> x y Kx Ky.
  rewrite !inner_metric_distanceE scalar_inner_normE.
  apply: (@mk2_10_5_scalar_average_difference_bound R T mu _ _ _ _ _ measure_mu mass
    (integral x Kx) (integral y Ky)).
  apply: (@measure_almost_everywhere_mono R T mu measure_mu _ _ _ inside)=> t within.
  have [a [h [a0 [_ [[h0 bound] combined]]]]] := sizes t within.
  have h_cap : h <= B/c.
    rewrite ler_pdivlMr // mulrC.
    by apply: le_trans _ combined; rewrite lerDr.
  have raw := bound x y Kx Ky.
  rewrite !inner_metric_distanceE scalar_inner_normE in raw.
  apply: le_trans raw _.
  exact: (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ h_cap).
have c_cancel : c*(B/c)=B.
  have cn : c != 0 by rewrite (gt_eqF c0).
  by rewrite mulrCA mulfV // mulr1.
change (B+c*(B/c)<=2*B).
by rewrite c_cancel mulrDl mul1r.
Qed.

End DecayJetAveragedSize.
