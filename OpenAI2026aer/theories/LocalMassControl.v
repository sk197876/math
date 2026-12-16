(** OpenAI (2026), section 7, blueprint ce:new-typical.
    A density bound at the centre gives a common mass bound for
    all the smaller balls centred in the chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground MetricClosedBalls EuclideanBallVolume
  MeasureUP MeasureBasic MetricDensities MetricDensityNumericalBounds
  PositiveRadiusLimits PositiveRadiusFiniteApproximation PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalIntegralDensity AllardLocalFirstVariation AllardCompactnessStatement.
From OpenAI2026aer Require Import StationaryDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LocalMassControl.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation B := (@metric_closed_ball R X).
Local Notation omega := (euclidean_unit_ball_volume R k).
Hypotheses (open_U : open U) (integral_V : is_local_integral_varifold V)
  (stationary : @allard_local_total_first_variation R n k U V U = 0%E).

(** Source for [aer_uniform_ball_mass]: blueprint ce:new-typical.
    Enlarge a ball about x to radius r. It then lies in the ball of
    radius 2r about a, where the density bound applies. *)
Theorem aer_uniform_ball_mass (a : X) (c : R) :
  U a -> partial_function_graph (metric_density k mu) a c%:E ->
  exists d, 0 < d /\ forall r, 0 < r <= d ->
    B a (2*r) `<=` U /\
    forall x s, B a r x -> 0 < s <= r ->
      (mu (B x s) <= ((c+1) * omega * 2^+k * s^+k)%:E)%E.
Proof.
move=> Ua density.
have is_mu := local_varifold_weight_is_measure integral_V.1.
have [rho rho0 small] := (metricType_numDomainType.nbhs_mdistP a U).1
  (open_nbhs_nbhs (conj open_U Ua)).
have {}rho0 : (0 : R) < rho by [].
have upper : (positive_radius_upper_limit (metric_ball_density k mu a) <= c%:E)%E.
  by change (upper_metric_density k mu a <= c%:E)%E; rewrite density.1.
have [b [b0 bounded]] := positive_radius_upper_finite_approximation upper ltr01.
exists (Num.min (rho/4) (b/4)); split; first by rewrite lt_min !divr_gt0.
move=> r /andP[r0 small_r].
move: small_r; rewrite le_min=> /andP[hr hb].
have r2 : 0 < 2*r < b by apply/andP; split; lra.
have inside : B a (2*r) `<=` U.
  by move=> y hy; apply: small; apply: le_lt_trans hy _; lra.
split=> // x s ax /andP[s0 sr].
have sub : B x r `<=` B a (2*r).
  move=> y hy; apply: le_trans (metric_triangle a x y) _.
  by apply: le_trans (lerD ax hy) _; rewrite mulr_natl mulr2n.
have bound := metric_ball_density_value_bound (andP r2).1 (bounded _ r2).
rewrite exprMn !mulrA in bound.
have large := le_trans (measure_mono is_mu sub) bound.
have small_ball : B x s `<=` B x r by move=> y hy; exact: le_trans hy sr.
have finite A : A `<=` B x r -> mu A \is a fin_num.
  move=> smaller; rewrite ge0_fin_numE; last exact: measure_nonnegative is_mu _.
  exact: le_lt_trans (le_trans (measure_mono is_mu smaller) large) (ltry _).
have [_ [_ monotone _]] := aer_2_1_density_closed_balls open_U integral_V stationary
  r0 (subset_trans sub inside).
have compare := monotone s r s0 sr (lexx _).
have self : B x r `<=` B x r by [].
rewrite -(fineK (finite _ self)) lee_fin in large.
rewrite -(fineK (finite _ small_ball)) lee_fin -ler_pdivrMr ?exprn_gt0 //.
rewrite mulrC; apply: le_trans compare _.
by rewrite mulrC ler_pdivrMr ?exprn_gt0.
Qed.
End LocalMassControl.
