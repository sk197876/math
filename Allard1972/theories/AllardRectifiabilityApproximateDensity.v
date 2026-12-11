(** Allard (1972), proof of 5.5(1), p. 451, using Federer
    2.8.18 and 2.9.13. Only the lower side of approximate
    continuity is needed for the tangent lower-density bound.
    Apply the density-point property to the complements of
    rational lower strata and take one common conull set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions cardinality reals ereal topology.
From Federer Require Import MetricClosedBalls MetricDensities ExtendedRealOrderTopology CountableOrderIntervals
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasurableRealPairs
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureDerivationContext MeasureDensityPoints DensityMeasurableSets CenteredBallRelations
  PositiveRadiusLimits PositiveRadiusFiniteApproximation PositiveRadiusLimitBounds.
From Allard Require Import AllardDensityIdentification AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RectifiabilityApproximateDensity.
Variables (R : realType) (X : metricType R) (k : nat) (mu : set X -> \bar R).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (@centered_closed_ball_relation R X).
Local Notation degree := (@metric_density R X k mu).
Local Notation low t := (partial_function_preimage degree [set s | (s < (t:R)%:E)%E]).
Local Notation ratio t a := (fun r => (mu (low t `&` B a r) / mu (B a r))%E).

Theorem allard_5_5_approximate_density_lower :
  is_measure_derivation_context mu V ->
  @is_measure_measurable_function R X (extended_real_line R) mu degree ->
  measure_almost_everywhere mu [set a : X | forall d : R,
    partial_function_graph degree a d%:E -> forall c, c < d ->
    (positive_radius_upper_limit (ratio c a) <= 0)%E].
Proof.
move=> context measured.
have derivation := derivation_context_measure context.
have measure_mu := derivation_measure_law derivation.
have good q : measure_almost_everywhere mu [set a : X | ~ low (ratr q) a ->
    (positive_radius_upper_limit (ratio (ratr q) a) <= 0)%E].
  have measurable_low : measure_measurable mu (low (ratr q)).
    apply: (@measurable_function_open_preimage R X (extended_real_line R) mu degree measured).
    exact: (@order_strict_lower_ray_open _ (extended_real_line R) (ratr q)%:E).
  have measurable_high := measure_measurable_complement measurable_low.
  have almost := (density_complement_zero_points_conclusions (~` low (ratr q)) context).2.2.2.1 measurable_high.
  have implic := (measure_almost_everywhere_on_implication _ _ _).1 almost.
  apply: (measure_almost_everywhere_mono measure_mu _ implic)=> a at_a high_a.
  have on_q := at_a high_a.
  rewrite /measure_density_complement_zero_points /= setCK in on_q.
  have [upper _] := allard_centered_finite_derivate_radius_limits derivation on_q.
  by change (positive_radius_upper_limit (ratio (ratr q) a) = (0:R)%:E) in upper; rewrite upper.
have all_rational := @measure_almost_everywhere_countable R X rat mu measure_mu setT
  (fun q => [set a : X | ~ low (ratr q) a -> (positive_radius_upper_limit (ratio (ratr q) a) <= 0)%E])
  (countableP _) (fun q _ => good q).
apply: (measure_almost_everywhere_mono measure_mu _ all_rational)=> a at_a d value c cd.
have [q [cq qd]] := @real_rationals_order_dense R c d cd.
have outside : ~ low (ratr q) a.
  move=> [s [at_s below]]; have eq := partial_function_single_valued at_s value.
  change (is_true ((s < (ratr q : R)%:E)%E)) in below.
  by move: below; rewrite eq lte_fin ltNge (ltW qd).
have upper := at_a q Logic.I outside.
apply: ereal_ge_real_approx=> b b0.
have bpos : 0 < b by move: b0; rewrite lte_fin.
have [e [e0 all_small]] := positive_radius_upper_finite_approximation upper bpos.
apply: (positive_radius_upper_eventual_bound e0)=> r range.
have low_subset : low c `<=` low (ratr q).
  move=> x [s [at_s hs]]; exists s; split=> //.
  exact: lt_trans hs (ltac:(by rewrite lte_fin) : (c%:E < (ratr q : R)%:E)%E).
have monotone := @measure_mono R X mu measure_mu (low c `&` B a r) (low (ratr q) `&` B a r)
  (fun x hx => conj (low_subset x hx.1) hx.2).
have denom : (0 <= (mu (B a r))^-1)%E by rewrite inve_ge0; exact: measure_nonnegative.
have quot := lee_wpmul2r denom monotone.
have bound := all_small r range.
by rewrite add0r in bound; exact: le_trans quot bound.
Qed.

End RectifiabilityApproximateDensity.
