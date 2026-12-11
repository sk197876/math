(** Federer (1969), 4.1.28, p. 386,
    implication (4) to (5): identify
    the variation tangent with the
    tangent of the original Hausdorff
    carrier. The positive integer length
    supplies a lower bound of one;
    countably many finite upper bands
    exhaust every finite multiplicity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import CountableOrderIntervals
  RealNormUP NormMetric ExtendedRealOrderTopology
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureAlmostOnCover
  BorelRegularMeasureUP HausdorffMeasure TopologicalBorel
  PartialFunctionUP SummableRealFunctionUP MeasurableFunctionUP MeasurableFunctionBorel
  MeasureDensityUP MeasureApproximateTangentUP WeightedBandApproximateTangents.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [positive_weighted_approximate_tangents]:
    the tangent identity in 4.1.28(5),
    p. 386, obtained from its
    original Hausdorff-carried field. The
    scalar length may be unbounded.
    Actual tangent cones, their null
    exceptions and all source dimensions
    are retained. *)
Theorem positive_weighted_approximate_tangents (R : realType)
    (X : lmodType R) (NX : X -> R) (hNX : is_real_norm NX) m
    (mu nu : set X -> \bar R) (k : X -> R) :
  is_measure mu -> is_measure nu ->
  @is_borel_regular_measure R (real_norm_metric_space hNX) mu ->
  @is_borel_regular_measure R (real_norm_metric_space hNX) nu ->
  mu setT < +oo -> nu setT < +oo ->
  (forall A, mu A <= @spherical_measure R (real_norm_metric_space hNX) m A) ->
  is_measure_density mu (real_total_integrand k) nu ->
  is_measure_measurable_function mu (real_total_integrand k) ->
  (forall x, (0 <= k x)%R) ->
  measure_almost_everywhere mu [set x | (1 <= k x)%R] ->
  measure_almost_everywhere mu [set a |
    measure_approximate_tangent_cone hNX mu m a =
    measure_approximate_tangent_cone hNX nu m a].
Proof.
move=> hMu hNu hMuBorel hNuBorel hMuFinite hNuFinite hDomination
  hDensity hK hNonnegative hLower.
pose E (j : nat) := [set x | (k x <= j.+1%:R)%R].
have hEMeasurable j : measure_measurable mu (E j).
  have hPreimage : E j = partial_function_preimage (real_total_integrand k)
      [set y : extended_real_line R | y <= (j.+1%:R : R)%:E].
    apply/seteqP; split.
    - move=> x hX; exists (k x)%:E; split.
      + exact: (real_total_integrand_graph k x _).2 (erefl _).
      + change (is_true ((k x)%:E <= (j.+1%:R : R)%:E)%E).
        by rewrite lee_fin.
    - move=> x [y [hValue hBound]].
      have hValueEq := (real_total_integrand_graph k x y).1 hValue.
      change (is_true (y <= (j.+1%:R : R)%:E)%E) in hBound.
      by rewrite -hValueEq lee_fin in hBound.
  rewrite hPreimage.
  apply: (@measurable_function_borel_preimage R X (extended_real_line R) mu hMu _ hK).
  apply: closed_borel_set.
  exact: (@order_closed_lower_ray_closed _
    [the orderTopologicalType _ of order_topology (\bar R)] (j.+1%:R : R)%:E).
have hCover : (\bigcup_j E j) = setT.
  apply/seteqP; split=> x _; first exact: Logic.I.
  exists (Num.bound (k x)); first exact: Logic.I.
  change (is_true (k x <= (Num.bound (k x)).+1%:R)%R).
  have hBound := archi_boundP (hNonnegative x).
  apply: le_trans (ltW hBound) _.
  by rewrite ler_nat.
have hLoss : mu (setT `\` (\bigcup_(j in setT) E j)) = 0.
  by rewrite hCover setDv (measure_empty hMu).
have hLocal j : setT j -> measure_almost_everywhere_on mu (E j) [set a |
    measure_approximate_tangent_cone hNX mu m a =
    measure_approximate_tangent_cone hNX nu m a].
  move=> _.
  apply: (@weighted_band_approximate_tangents R X NX hNX m mu nu k (E j)
    (j.+1%:R) hMu hNu hMuBorel hNuBorel hMuFinite hNuFinite hDomination
    hDensity hNonnegative hLower (hEMeasurable j)).
  - by rewrite ltr0n.
  - by move=> x hX.
apply/(measure_almost_everywhere_on_whole mu _).
exact: @measure_almost_on_countable_cover R X nat mu setT setT E _
  hMu (countableP _) hLoss hLocal.
Qed.
