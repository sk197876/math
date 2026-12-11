(** Allard (1972), proof of 5.1(1), p. 445.
    Form the actual primitive of the logarithmic
    rate on the radial interval, with value zero
    at the lower endpoint. Federer 2.9.25 gives
    absolute continuity and the almost-everywhere
    derivative used in the integrating factor. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure EuclideanLebesgueHaar
  IntervalBumpFunctions ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  SummableRealFunctionUP SummableSubsetRestriction NullSubsetIntegral
  PartialFunctionUP PartialZeroExtension TopologicalBorel BorelRegularMeasureUP
  RealAbsoluteContinuityUP RealCurveDerivativeUP SummablePrimitiveAbsoluteContinuity SummablePrimitiveDifferentiation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialLogPrimitive.
Variable R : realType.
Local Notation S := (real_line_metric R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Variables (r s : R) (rate : S -> R).
Local Notation raw := (real_total_integrand rate).
Local Notation segment a b := [set t : S | (a <= t) && (t <= b)].
Local Notation F := (partial_function_zero_extension 0%E (segment r s) raw).

Theorem allard_radial_log_primitive :
  r <= s -> is_measure_summable lambda F ->
  exists u : S -> R, [ /\ u r = 0, is_absolutely_continuous_real_curve u r s,
    (forall t : S, r <= t -> t <= s ->
      is_measure_subset_integral lambda (segment r t) raw (u t)%:E) &
    measure_almost_everywhere_on lambda (segment r s)
      [set t : S | has_real_curve_derivative u t (rate t)] ].
Proof.
move=> ordered summable_f.
have prefix_exists (t : S) : exists v : R,
    is_measure_subset_integral lambda (segment r t) F v%:E.
  have measurable_segment := @borel_regular_borel_measurable R S lambda hL
    (lebesgue_scalar_borel_regular R) _ (closed_borel_set (@segment_closed_real R r t)).
  exact: (@summable_measurable_zero_extension R S lambda hL (segment r t) F measurable_segment summable_f).
have [u prefix] := choice prefix_exists.
exists u; split.
- have singleton : segment r r = [set r].
    apply/seteqP; split=> x.
    + move=> /andP [hrx hxr]; change (x = r).
      by apply/le_anti/andP; split.
    + by move=> ->; rewrite /= lexx.
  have h := prefix r; rewrite singleton in h.
  exact: EFin_inj (measure_integral_unique h
    (@null_target_subset_integral R S lambda F [set r] hL (lebesgue_scalar_singleton r))).
- exact: (@summable_primitive_absolute_continuity R F u r s summable_f (fun t _ _ => prefix t)).
- move=> t lower upper.
  have h := prefix t.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  rewrite !partial_function_zero_extension_graph.
  have subset : segment r t `<=` segment r s.
    by move=> y /andP [hy hz]; rewrite /= hy (le_trans hz upper).
  case: (pselect ((segment r t) x))=> inside.
  + have inside_big := subset x inside.
    split.
    * move=> [[_ [[_ eqv]|[outside _]]]|[outside _]].
      - by left; split.
      - exact: False_ind _ (outside inside_big).
      - exact: False_ind _ (outside inside).
    * move=> [[_ eqv]|[outside _]]; last exact: False_ind _ (outside inside).
      by left; split=> //; left; split.
  + split.
    * by move=> [[bad _]|[_ ->]]; [exact: False_ind _ (inside bad) | right; split].
    * by move=> [[bad _]|[_ ->]]; [exact: False_ind _ (inside bad) | right; split].
- have h := @summable_primitive_derivative_almost_everywhere R F u r s summable_f (fun t _ _ => prefix t).
  apply: (@measure_null_subset R S lambda hL _ _ _ h)=> x [hx no_derivative]; split; first exact: hx.
  move=> [v [derivative graph_f]]; apply: no_derivative.
  rewrite /F partial_function_zero_extension_graph in graph_f.
  have rv : rate x = v.
    move: graph_f=> [[_ hg]|[outside _]]; last exact: False_ind _ (outside hx).
    rewrite real_total_integrand_graph in hg.
    exact: EFin_inj hg.
  change (has_real_curve_derivative u x (rate x)).
  by rewrite rv.
Qed.

End RadialLogPrimitive.
