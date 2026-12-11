(** Federer (1969), 4.1.31, p. 390:
    local almost-everywhere oscillation bounds
    give the original genuine ball mean
    limit at the specified point.
    Every denominator remains positive and finite. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionBasic
  SummableRealFunctionUP MetricClosedBalls MeasureUP MeasureAlmostUP
  MeasureSubsetIntegral FiniteSubsetRealAlmostBounds BallIntegralQuotientLimitUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [ball_integral_limit_from_local_oscillation]:
    the scalar estimate in the
    original orientation postscript, 4.1.31,
    p. 390. The current representation
    will supply the actual finite numerator;
    continuity supplies the local oscillation. *)
Theorem ball_integral_limit_from_local_oscillation
    (R : realType) (X : metricType R)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (f : X -> R) (x : X) (l cap : R) :
  0 < cap ->
  (forall r, 0 < r -> r < cap ->
    measure_measurable mu (metric_closed_ball x r) /\
    exists J mass : R, mu (metric_closed_ball x r) = mass%:E /\
      0 < mass /\ is_measure_subset_integral mu (metric_closed_ball x r)
        (real_total_integrand f) J%:E) ->
  (forall e : R, 0 < e -> exists d : R, 0 < d /\
    forall r : R, 0 < r -> r < d ->
      measure_almost_everywhere_on mu (metric_closed_ball x r)
        [set z | l - e <= f z <= l + e]) ->
  is_ball_integral_quotient_limit mu (real_total_integrand f) x l.
Proof.
move=> hCap hFinite hOscillation epsilon hEpsilon.
have hHalf : 0 < epsilon / 2 by lra.
have [d [hD hSmall]] := hOscillation (epsilon / 2) hHalf.
exists (Num.min cap d); split; first by rewrite lt_min hCap hD.
move=> r hR hRD.
have /andP [hRCap hRSmall] : (r < cap) && (r < d).
  by move: hRD; rewrite lt_min.
have [hBall [J [mass [hMass [hPositive hJ]]]]] := hFinite r hR hRCap.
have /andP [hLower hUpper] :=
  @finite_subset_real_almost_constant_bounds R X mu hm
    (metric_closed_ball x r) f mass J (l - epsilon / 2) (l + epsilon / 2)
    hBall hMass (hSmall r hR hRSmall) hJ.
have hQuotientLower : l - epsilon / 2 <= J / mass.
  by rewrite ler_pdivlMr //.
have hQuotientUpper : J / mass <= l + epsilon / 2.
  by rewrite ler_pdivrMr //.
exists J, mass; split; first exact hMass.
split; first exact hPositive.
split; first exact hJ.
rewrite ltr_norml; apply/andP; split; lra.
Qed.
