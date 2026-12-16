(** Menne (2012), proof of Lemma 6.1 for a scalar weak derivative.
    Pass a uniform L2 estimate to the L1 limit of the centred
    regularisations using an almost-everywhere convergent subsequence. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import RealNormUP NormMetric ScalarNormMetricCompleteness
  MeasureUP MeasureIntegralUP MeasureScalarL1Convergence MeasureConvergentSubsequence MeasurableRealNormed MeasurableNormedFunctionUP
  ExtendedRealOrderLimit TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  TotalScalarLpLowerSemicontinuity TotalScalarPairing.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationStrongLoneLimit.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Local Notation L p := (total_scalar_lp mu (p:R)%:E).
Local Notation N p := (finite_total_scalar_lp_norm mu (p:R)%:E).

Lemma menne_6_1_ltwo_bound_at_lone_limit (f : nat -> X -> R) (u : X -> R) (M : R) :
  is_measure mu -> L 1 u -> (forall n, L 1 (f n)) ->
  extended_order_limit (fun n => (N 1 (fun x => f n x-u x))%:E) 0%E ->
  (forall n, (total_scalar_lp_norm mu (2:R)%:E (f n) <= M%:E)%E) ->
  (L 2 u /\ N 2 u <= M).
Proof.
move=> measure_mu Lu Lf convergence bound.
have absolute_integral n := @total_scalar_lone_absolute_integral R X mu measure_mu _
  (@total_scalar_lp_subtract R X mu measure_mu (1:R)%:E (f n) u (Lf n) Lu).
have in_measure := @real_total_l1_converges_in_measure R X mu measure_mu f u _ absolute_integral convergence.
have normed g : L 1 g -> is_measurable_normed_function mu (total_scalar_function g).
  by move=> Lg; exact: (@measurable_real_function_in_normed_space R X mu measure_mu _ Lg.2.1).
have [s [strict almost]] := @convergent_in_measure_almost_subsequence R X R^o (fun y => `|y|)
  (scalar_absolute_value_norm R) (@ScalarNormMetricCompleteness.scalar_norm_metric_complete R) mu measure_mu
  (fun n => total_scalar_function (f n)) (total_scalar_function u) (fun n => normed (f n) (Lf n)) (normed u Lu) in_measure.
have p1 : (1 <= (2:R)%:E)%E by rewrite lee_fin ler1n.
have uniform := @total_scalar_lp_limit_uniform_bound R X mu measure_mu (2:R)%:E
  (fun n => f (s n)) u M p1 (fun n => (Lf (s n)).2.1) Lu.2.1 almost (fun n => bound (s n)).
have Lu2 : L 2 u.
  split=> //; split; first exact: Lu.2.1.
  split; last exact: Lu.2.2.2.
  exact: le_lt_trans uniform (ltry _).
split=> //.
by rewrite -lee_fin (finite_total_scalar_lp_norm_exact measure_mu Lu2).
Qed.

End InterpolationStrongLoneLimit.
