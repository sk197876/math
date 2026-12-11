(** Federer (1969), 4.1.28, p. 386,
    implication (4) to (5): the
    approximate tangent is unchanged by
    a positive integer multiplicity. Compare
    the measures first on an arbitrary
    finite multiplicity band, then use
    the omitted-set density theorem and
    the preceding actual tangent laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric ExtendedRealOrderTopology
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  BorelRegularMeasureUP RegularMeasureUP HausdorffMeasure
  PartialFunctionUP PartialExtendedOrderLoci SummableRealFunctionUP
  MeasureDensityUP MeasureDensityMeasurable RealFiniteDensityIntegral
  FinitePositiveDensityLower NonnegativeDensitySetUpperBound
  MeasureApproximateTangentUP ComparableMeasureTangents
  SphericalDominatedTangentRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [weighted_band_approximate_tangents]:
    the multiplicity-band comparison supporting
    4.1.28(5), p. 386. The lower
    bound holds only almost everywhere;
    the upper bound applies only on
    the chosen band. No bound on
    the full original multiplicity is added. *)
Theorem weighted_band_approximate_tangents (R : realType)
    (X : lmodType R) (NX : X -> R) (hNX : is_real_norm NX) m
    (mu nu : set X -> \bar R) (k : X -> R) (E : set X) (C : R) :
  is_measure mu -> is_measure nu ->
  @is_borel_regular_measure R (real_norm_metric_space hNX) mu ->
  @is_borel_regular_measure R (real_norm_metric_space hNX) nu ->
  mu setT < +oo -> nu setT < +oo ->
  (forall A, mu A <= @spherical_measure R (real_norm_metric_space hNX) m A) ->
  is_measure_density mu (real_total_integrand k) nu ->
  (forall x, (0 <= k x)%R) ->
  measure_almost_everywhere mu [set x | (1 <= k x)%R] ->
  measure_measurable mu E -> (0 < C)%R ->
  (forall x, E x -> (k x <= C)%R) ->
  measure_almost_everywhere_on mu E [set a |
    measure_approximate_tangent_cone hNX mu m a =
    measure_approximate_tangent_cone hNX nu m a].
Proof.
move=> hMu hNu hMuBorel hNuBorel hMuFinite hNuFinite hDomination
  hDensity hNonnegative hLower hE hC hUpper.
pose M := real_norm_metric_space hNX.
have hPositive : measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (real_total_integrand k)).
  apply: (@measure_almost_everywhere_mono R X mu hMu setT _ _
    (measure_almost_everywhere_true hMu)) => x _.
  exists (k x)%:E; split.
  - exact: (real_total_integrand_graph k x _).2 (erefl _).
  - by rewrite lee_fin; exact: hNonnegative.
have hENu := @measure_density_preserves_measurable_sets R X mu nu hMu
  (real_total_integrand k) E hDensity hPositive hE.
have hScaledLower : measure_almost_everywhere mu [set x | (1 <= 1*k x)%R].
  apply: (@measure_almost_everywhere_mono R X mu hMu _ _ _ hLower) => x hx.
  change (is_true (1 <= 1*k x)%R); by rewrite mul1r.
have hMuNu A : mu A <= nu A.
  have h := @finite_positive_density_lower R X mu nu hMu k hDensity
    hNonnegative 1%R (@ltr01 R) hScaledLower A.
  by rewrite mul1e in h.
have hBandUpper A : measure_restrict nu E A <= C%:E*measure_restrict mu E A.
  apply: (@nonnegative_density_set_upper_bound R X mu nu hMu
    (fun x => (k x)%:E) (E `&` A) C (@borel_regular_is_regular R M mu hMu hMuBorel)
    (real_finite_density_total_laws hDensity) hC) => x [hX _].
  rewrite lee_fin; exact: hUpper x hX.
have hBandEquality a :
    measure_approximate_tangent_cone hNX (measure_restrict mu E) m a =
    measure_approximate_tangent_cone hNX (measure_restrict nu E) m a.
  apply: (@comparable_measure_approximate_tangents R X NX hNX m
    (measure_restrict mu E) (measure_restrict nu E) a 1%R C
    (measure_restrict_is_measure hMu E) (measure_restrict_is_measure hNu E)
    (@ltr01 R) hC) => A; last exact: hBandUpper.
  rewrite mul1e; exact: (hMuNu (E `&` A)).
have hMuRestriction := @spherical_dominated_tangent_restriction R X NX hNX m
  mu mu E hMu hMuBorel hMuFinite hMu hDomination hE.
have hNuRestriction := @spherical_dominated_tangent_restriction R X NX hNX m
  nu mu E hNu hNuBorel hNuFinite hMu hDomination hENu.
apply/measure_almost_everywhere_on_implication.
have hMuGood := (measure_almost_everywhere_on_implication mu E _).1 hMuRestriction.
have hNuGood := (measure_almost_everywhere_on_implication mu E _).1 hNuRestriction.
apply: (@measure_almost_everywhere_mono R X mu hMu _ _ _
  (measure_almost_everywhere_and hMu hMuGood hNuGood)) => a [hMuAt hNuAt] hAtE.
exact: eq_trans (esym (hMuAt hAtE)) (eq_trans (hBandEquality a) (hNuAt hAtE)).
Qed.
