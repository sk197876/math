(** Allard (1972), proof of 5.1(3), p. 446.
    Bound the exponential factor from 5.1(1) by the printed
    uniform variation bound times the interval length. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype ring.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure EuclideanLebesgueHaar
  SubsetIntegralUpperConstant MeasureUP MeasureBasic MeasureSubsetIntegral BorelRegularMeasureUP
  IntervalBumpFunctions TopologicalBorel PartialFunctionUP SummableRealFunctionUP
  RealExponentialUP RealExponentialSealed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialExponentialComparison.
Variables (R : realType) (r s M : R).
Local Notation S := (real_line_metric R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

Lemma allard_radial_constant_rate_bound (rate : S -> R) (u : R) :
  r <= s -> 0 < M -> (forall t : S, r <= t -> t <= s -> rate t <= M) ->
  is_measure_subset_integral lambda `[r,s] (real_total_integrand rate) u%:E ->
  u <= M*(s-r).
Proof.
move=> ordered M0 bound integral.
have m_segment := @borel_regular_borel_measurable R S lambda hL
  (lebesgue_scalar_borel_regular R) _ (closed_borel_set (@segment_closed_real R r s)).
have upper (t : S) z : ((r <= t) && (t <= s)) ->
    partial_function_graph (real_total_integrand rate) t z -> (z <= M%:E)%E.
  move=> /andP [rt ts] h; rewrite real_total_integrand_graph in h.
  by rewrite -h lee_fin; exact: bound.
have h := @subset_integral_positive_constant_upper_bound R S lambda hL `[r,s]
  (real_total_integrand rate) u%:E M m_segment M0 upper integral.
by rewrite lebesgue_scalar_segment // -EFinM lee_fin in h.
Qed.

Lemma allard_radial_exponential_comparison (A B u : R) :
  0 <= B -> u <= M*(s-r) -> A <= B*exp u ->
  A*exp (M*r) <= B*exp (M*s).
Proof.
move=> B0 upper lower.
have le_exponential : exp u <= exp (M*(s-r)).
  by rewrite leNgt (real_exponential_strict_order laws) -leNgt.
have positive := real_exponential_positive laws (M*r).
have h1 := ler_wpM2r (ltW positive) lower.
have h2 := ler_wpM2r (ltW positive) (ler_wpM2l B0 le_exponential).
apply: le_trans h1 _.
apply: le_trans h2 _.
have exponent : M*(s-r)+M*r = M*s by ring.
by rewrite -mulrA -(real_exponential_add laws) exponent.
Qed.

End RadialExponentialComparison.
