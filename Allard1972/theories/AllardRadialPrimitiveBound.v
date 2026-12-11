(** Allard (1972), proof of 5.1(1), p. 445.
    The uniform bound for the logarithmic rate also bounds each
    increment of its indefinite integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure EuclideanLebesgueHaar
  RealSegmentIntegralDifference IntervalBumpFunctions EuclideanLebesgueCompactInner
  PartialFunctionUP PartialExtendedOrderLoci PartialAbsolutePartsGraph
  MeasureUP MeasureBasic RadonBorelRegularity MeasureIntegralUP MeasureSubsetIntegral MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic SubsetIntegralUpperConstant
  SubsetAbsoluteIntegral BorelRegularMeasureUP TopologicalBorel ExtendedRealOrderTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialPrimitiveBound.
Variable R : realType.
Local Notation S := (real_line_metric R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Variables (r s M : R) (u rate : S -> R).
Local Notation f := (real_total_integrand rate).

Theorem allard_radial_log_primitive_lipschitz :
  0 < M ->
  (forall t : S, r <= t -> t <= s -> `|rate t| <= M) ->
  (forall t : S, r <= t -> t <= s ->
    is_measure_subset_integral lambda `[r,t] f (u t)%:E) ->
  forall x y : S, r <= x -> x <= s -> r <= y -> y <= s ->
    `|u x-u y| <= M * `|x-y|.
Proof.
move=> M0 rate_bound prefix.
have forward (x y : S) : r <= x -> x <= y -> y <= s -> `|u y-u x| <= M*(y-x).
  move=> rx xy ys.
  have along_x := prefix x rx (le_trans xy ys).
  have along_y := prefix y (le_trans rx xy) ys.
  have step := @lebesgue_segment_integral_finite_difference R f r x y (u x) (u y) rx xy along_x along_y.
  have [v [absolute_step lower]] := @subset_integral_absolute_bound R S lambda hL `[x,y] f (u y-u x) step.
  have segment_meas := @borel_regular_borel_measurable R S lambda hL
    (lebesgue_scalar_borel_regular R) _ (closed_borel_set (@segment_closed_real R x y)).
  have local_bound (t : S) j : (x <= t) && (t <= y) ->
      partial_function_graph (partial_extended_function_absolute_value f) t j -> (j <= M%:E)%E.
    move=> in_interval [q [q_value j_value]].
    rewrite real_total_integrand_graph in q_value.
    rewrite -j_value -q_value abse_EFin lee_fin.
    have /andP [xt ty] : (x <= t) && (t <= y) by exact: in_interval.
    exact: rate_bound t (le_trans rx xt) (le_trans ty ys).
  have upper := @subset_integral_positive_constant_upper_bound R S lambda hL `[x,y]
    (partial_extended_function_absolute_value f) v M segment_meas M0 local_bound absolute_step.
  have h := le_trans lower upper.
  by rewrite lebesgue_scalar_segment // -EFinM lee_fin in h.
move=> x y rx xs ry ys.
case: (lerP x y)=> order_xy.
- rewrite (distrC (u x) (u y)).
  exact: forward x y rx order_xy ys.
- have positive : 0 <= x-y by rewrite subr_ge0 ltW.
  rewrite ?(ger0_norm positive).
  exact: forward y x ry (ltW order_xy) xs.
Qed.

End RadialPrimitiveBound.
