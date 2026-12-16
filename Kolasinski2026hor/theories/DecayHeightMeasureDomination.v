(** Kolasiński, Lemma 10.7, eq:measurecomparison. On a compact
    ball, the Hausdorff measure of the density carrier is bounded
    by the weight of the varifold. Transfer nonnegative upper
    integrals using the fibre sums of Federer's step functions. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  MeasureUP MeasureBasic BorelRegularMeasureUP TopologicalBorel BorelDominatedMeasureTransfer
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasureIntegralUP MeasureIntegralBounds
  MeasureStepFunctionUP NumericalSum NonnegativeSum SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayHeightMeasureDomination.
Variables (R : realType) (X : topologicalType) (mu nu : set X -> \bar R).

Theorem mk2_10_7_upper_integral_measure_domination (f : X -> R) :
  is_measure mu -> is_measure nu -> is_borel_regular_measure mu -> (mu setT < +oo)%E ->
  (forall B, borel_set B -> measure_measurable nu B) -> (forall B, (nu B <= mu B)%E) ->
  (forall x, 0 <= f x) ->
  (measure_upper_integral nu (real_total_integrand f) <= measure_upper_integral mu (real_total_integrand f))%E.
Proof.
move=> measure_mu measure_nu regular_mu finite_mu borel_nu dominated nonnegative.
apply: (measure_upper_integral_specification mu _).2=> b [u [[step upper] value]].
have null_transfer A := @dominated_measure_null R X mu nu measure_nu dominated A.
have measurable_u : is_measure_measurable_function nu u.
  constructor.
  - exact: (null_transfer _ (measurable_function_domain (step_function_measurable step))).
  move=> S open_S.
  have preimage := @measurable_function_open_preimage R X (real_line_metric R) mu u
    (step_function_measurable step) S open_S.
  have finite : (mu (partial_function_preimage u S) < +oo)%E.
    exact: le_lt_trans (measure_mono measure_mu (subsetT _)) finite_mu.
  exact: (@borel_dominated_finite_measurable R X mu nu measure_mu measure_nu regular_mu borel_nu dominated _ preimage finite).
pose fibre y := partial_function_preimage u [set y].
have negative_fibre y : y < 0 -> mu (fibre y) = 0%E.
  move=> y0.
  apply: (@measure_null_subset R X mu measure_mu _ _ _ upper)=> x [t [graph equal]].
  change (t = y) in equal; subst t.
  move=> [a [z [at_a [at_z order]]]].
  have same_a : a = y := partial_function_single_valued at_a graph.
  rewrite same_a in order.
  rewrite real_total_integrand_graph in at_z; subst z.
  by have h := le_lt_trans order (ltac:(by rewrite lte_fin) : (y%:E < 0)%E);
    move: h; rewrite lte_fin ltNge nonnegative.
have compare y : (0 <= y%:E*nu (fibre y) <= y%:E*mu (fibre y))%E.
  apply/andP; case: (ltP y 0)=> [negative|positive].
  - have h := negative_fibre y negative.
    by rewrite h (null_transfer _ h) !mule0.
  have y0 : (0 <= y%:E)%E by rewrite lee_fin.
  have order : (y%:E*nu (fibre y) <= y%:E*mu (fibre y))%E := lee_wpmul2l y0 (dominated (fibre y)).
  by split; [exact: mule_ge0 y0 (measure_nonnegative measure_nu _)|exact order].
pose a := nonnegative_sum setT (fun y : R => y%:E*nu (fibre y))%E.
have value_nu : is_measure_step_integral nu u a.
  rewrite /is_measure_step_integral /a /fibre; apply: numerical_sum_nonnegative=> y _.
  exact: (andP (compare y)).1.
have mu0 y : (0 <= y%:E*mu (fibre y))%E.
  have /andP[positive order] := compare y; exact: le_trans positive order.
have sum_mu := @numerical_sum_nonnegative R R setT (fun y => y%:E*mu (fibre y))%E (fun y _ => mu0 y).
rewrite /is_measure_step_integral -/fibre sum_mu in value.
injection value as <-.
have an_upper : is_measure_upper_function nu (real_total_integrand f) u.
  split; last exact: null_transfer _ upper.
  exact: (Build_is_measure_step_function measurable_u (step_function_countable_range step) (ex_intro _ a value_nu)).
apply: le_trans (@measure_upper_integral_bound R X nu _ u a an_upper value_nu) _.
apply: nonnegative_sum_mono=> y _; exact: (andP (compare y)).2.
Qed.

End DecayHeightMeasureDomination.
