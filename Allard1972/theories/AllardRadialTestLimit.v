(** Allard (1972), proof of 5.1(1), p. 445.
    Pass to the limit in compact radial tests with
    a common summable bound. The interval cutoffs
    eventually agree with the desired value at
    each radius, including the endpoints. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology ExtendedRealOrderLimit
  PartialFunctionUP PartialExtendedOrderLoci PartialDominatedConvergence PartialAbsolutePartsGraph
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralUniqueness
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic MeasureBoundedConvergence
  CompactSupportFunctionUP RadonMeasureUP RadonBorelRegularity MeasureCharacteristicIntegral
  CharacteristicFunctionUP CharacteristicFunctionConstruction.
From Allard Require Import AllardWeakTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialTestLimit.
Variables (R : realType) (X : topologicalType).
Local Notation S := (real_line_metric R).

Theorem allard_radial_eventual_test_limit (mu : set X -> \bar R)
    (f : nat -> X -> R) (g : X -> R) (K : set X) (M : R) :
  is_measure mu -> is_radon_measure mu -> compact K ->
  (forall n, compactly_supported_continuous_functions (f n)) ->
  is_measure_measurable_function mu (real_total_integrand g) ->
  (forall n x, `|f n x| <= M) ->
  (forall n x, ~ K x -> f n x = 0) ->
  (forall x, exists j, forall n, (j <= n)%N -> f n x = g x) ->
  is_measure_integral mu (real_total_integrand g) (radon_value mu g)%:E /\
  (fun n => (radon_value mu (f n) : S)) @ \oo --> (radon_value mu g : S).
Proof.
move=> measure_mu radon_mu compact_K compact_f measurable_g bound_f off_K eventually.
have K_meas := radon_compact_measurable measure_mu radon_mu compact_K.
have finite_K : mu K \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_mu K)).
  exact (@radon_compact_finite R X mu radon_mu K compact_K).
have [chi characteristic_K] := @characteristic_function_exists R X K.
have chi_integral : is_measure_integral mu (real_total_integrand chi) (fine (mu K))%:E.
  rewrite fineK //.
  exact: (@measure_characteristic_integral R X mu measure_mu K chi characteristic_K K_meas).
pose H x := M*chi x.
have summable_H : is_measure_summable mu (real_total_integrand H).
  exists (M*fine (mu K)).
  exact (@real_total_integral_scale R X mu measure_mu chi (fine (mu K)) M chi_integral).
have integrals n := radon_value_integral measure_mu radon_mu (compact_f n).
have dominated n : measure_almost_everywhere mu
    (partial_extended_le_locus (partial_extended_function_absolute_value (real_total_integrand (f n)))
      (real_total_integrand H)).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> x _.
  exists (`|f n x|)%:E,(H x)%:E; split.
  - exists (f n x)%:E; split; first by rewrite real_total_integrand_graph.
    by rewrite abse_EFin.
  - split; first by rewrite real_total_integrand_graph.
    rewrite lee_fin /H; case: (pselect (K x))=> inside.
    + by rewrite (characteristic_on_set characteristic_K inside) mulr1; exact: bound_f.
    + by rewrite (characteristic_off_set characteristic_K inside) (off_K n x inside) mulr0 normr0.
have converges : measure_almost_everywhere mu
    (partial_extended_convergence_locus (fun n => real_total_integrand (f n)) (real_total_integrand g)).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> x _.
  exists (fun n => (f n x)%:E), (g x)%:E; split.
  - by move=> n; rewrite real_total_integrand_graph.
  - split; first by rewrite real_total_integrand_graph.
    have [j equal] := eventually x.
    by split=> c hc; exists j=> n at_j; rewrite equal.
have [values [_ [a [value_f [value_g [_ [_ limit]]]]]]] :=
  @measure_bounded_convergence R X mu measure_mu (fun n => real_total_integrand (f n))
    (real_total_integrand g) (real_total_integrand H) summable_H
    (fun n => (integrals n).1) measurable_g dominated converges.
have eq_values : values = (fun n => radon_value mu (f n)).
  by apply: funext=> n; exact: EFin_inj (measure_integral_unique (value_f n) (integrals n)).
have eq_g := @radon_valueP R X mu g a value_g.
split; first by rewrite eq_g.
rewrite eq_g -eq_values.
move=> W neighbourhood_W.
have [e e0 in_W] := (proj1 (metricType_numDomainType.nbhs_mdistP (a : S) W)) neighbourhood_W.
have lower : ((a-e)%:E < a%:E)%E by rewrite lte_fin ltrBlDr ltrDl.
have upper : (a%:E < (a+e)%:E)%E by rewrite lte_fin ltrDl.
have [i eventually_lower] := limit.1 _ lower.
have [j eventually_upper] := limit.2 _ upper.
exists (maxn i j); first exact: Logic.I.
move=> n n_big; apply: in_W.
have lo := eventually_lower n (leq_trans (leq_maxl i j) n_big).
have hi := eventually_upper n (leq_trans (leq_maxr i j) n_big).
move: lo hi; rewrite !lte_fin=> lo hi.
change (`|a-values n| < e); rewrite ltr_norml; apply/andP; split; lra.
Qed.

End RadialTestLimit.
