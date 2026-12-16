(** Kolasiński, Lemma 9.6(4). The stationary case of Allard's
    monotonicity formula compares the density at the centre to the
    normalised mass of every admissible closed ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric MetricClosedBalls
  MetricSubsetBackground EuclideanBallVolume EuclideanClosedBallCompact CoveringFamilyUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureSupport MeasureSupportUP MeasureSupportLaws
  PartialFunctionUP MetricDensities PositiveRadiusLowerApproximation
  RealExponentialUP RealExponentialSealed RealDilationSlack.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardLocalIntegralDensity AllardMonotonicityLemma AllardMonotonicityDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayStationaryMass.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation B a r := (@metric_closed_ball R X a r).
Local Notation omega := (euclidean_unit_ball_volume R k).

Theorem mk2_9_6_stationary_mass_lower (a : X) (r : R) :
  open U -> allard_local_varifold V -> variation U = 0%E ->
  0 < r -> B a r `<=` U ->
  exists d : R, partial_function_graph (metric_density k mu) a d%:E /\
    ((d * omega * r^+k)%:E <= mu (B a r))%E.
Proof.
move=> open_U varifold stationary r0 admissible.
have zero := allard_stationary_local_zero varifold stationary.
have finite_variation (C : set X) : compact C -> C `<=` U -> (variation C < +oo)%E.
  by move=> _ C_U; rewrite zero // ltey.
have ball_sub t : t <= r -> B a t `<=` U.
  by move=> tr z tz; apply: admissible; exact: le_trans tz tr.
have variation_bound t : 0 < t -> t < r -> (variation (B a t) <= 0%:E * mu (B a t))%E.
  by move=> _ tr; rewrite zero ?mul0e //; exact: ball_sub (ltW tr).
have [_ [d [density bound]]] := @allard_monotonicity_density R n k U V a r 0
  open_U varifold finite_variation r0 admissible (lexx 0) variation_bound.
exists d; split; first exact: density.
have finite_mass : mu (B a r) \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative (local_varifold_weight_is_measure varifold) _.
  exact: (allard_local_weight_compact_finite open_U varifold finite_variation
    (@euclidean_closed_metric_ball_compact R n a r) admissible).
rewrite -(fineK finite_mass) lee_fin.
have positive_power : 0 < r^+k := exprn_gt0 k r0.
have lower := (bound r r0 (lexx r)).1.
rewrite mul0r (real_exponential_zero (@RealExponential.laws R)) mulr1 in lower.
rewrite [d * omega]mulrC.
by move: lower; rewrite [in leRHS]mulrC ler_pdivlMr.
Qed.

(** Hor, 9.6(5). Find a positive integer density in the open ball
    of radius [r-t] and use (4) on the ball of radius [t] there.
    The continuity of the radius power promotes the resulting
    bounds to radius [r] before taking the density at the centre. *)
Theorem mk2_9_6_support_density_lower (a : X) :
  open U -> is_local_integral_varifold V -> variation U = 0%E ->
  U a -> measure_support mu a ->
  exists d : R, partial_function_graph (metric_density k mu) a d%:E /\ 1 <= d.
Proof.
move=> open_U integral_V stationary a_U support_a.
have varifold := integral_V.1.
have measure_mu := local_varifold_weight_is_measure varifold.
have positive_integer := allard_local_3_5_1_c open_U integral_V.
have proper_ball_bound r t : 0 < t -> t < r -> B a r `<=` U ->
    ((omega * t^+k)%:E <= mu (B a r))%E.
  move=> t0 tr admissible.
  pose O := metric_open_ball a (r-t).
  have open_O := @metric_open_ball_open R X a (r-t).
  have a_O : O a by rewrite /O /metric_open_ball /mkset mdistxx subr_gt0.
  have positive := (measure_support_positive_neighborhood measure_mu
    (measure_support_specification mu) a).1 support_a O open_O a_O.
  have [y [y_O [q [q0 density_y]]]] :
      exists y, O y /\ exists q : nat, (0 < q)%N /\
        partial_function_graph (metric_density k mu) y (q%:R)%:E.
    apply: contrapT=> none.
    have null_O : mu O = 0%E.
      apply: (measure_null_subset measure_mu _ positive_integer).
      by move=> y y_O density_y; apply: none; exists y.
    by move: positive; rewrite null_O ltxx.
  have ball_sub : B y t `<=` B a r.
    move=> z z_B; apply: le_trans (metric_triangle a y z) _.
    have strict := ltr_leD y_O z_B.
    by apply: ltW; move: strict; rewrite subrK.
  have [d [density_d mass_d]] := mk2_9_6_stationary_mass_lower
    open_U varifold stationary t0 (subset_trans ball_sub admissible).
  have q_d := EFin_inj (partial_function_single_valued density_y density_d).
  have q_one : (1:R) <= q%:R by rewrite ler1n.
  apply: le_trans _ (le_trans mass_d (measure_mono measure_mu ball_sub)).
  rewrite -q_d lee_fin -mulrA -[leLHS]mul1r.
  apply: (@ler_wpM2r R _ _ _ _ q_one).
  exact: mulr_ge0 (ltW (euclidean_unit_ball_volumeE R k).2) (exprn_ge0 _ (ltW t0)).
have ball_bound r : 0 < r -> B a r `<=` U -> ((omega * r^+k)%:E <= mu (B a r))%E.
  move=> r0 admissible; rewrite leNgt; apply/negP=> smaller.
  have finite : mu (B a r) \is a fin_num.
    rewrite ge0_fin_numE; last exact: measure_nonnegative measure_mu _.
    exact: lt_trans smaller (ltry _).
  rewrite -(fineK finite) lte_fin in smaller.
  have [s [s1 scaled]] := real_positive_dilation_cost_slack k smaller.
  have s0 := lt_trans ltr01 s1.
  pose t := r/s.
  have t0 : 0 < t := divr_gt0 r0 s0.
  have tr : t < r.
    rewrite /t ltr_pdivrMr // -[ltLHS]mulr1.
    by rewrite ltr_pM2l.
  have lower := proper_ball_bound r t t0 tr admissible.
  rewrite -(fineK finite) lee_fin in lower.
  have rescaled := @ler_wpM2r R _ (exprn_ge0 k (ltW s0)) _ _ lower.
  rewrite -[in leLHS]mulrA -exprMn /t divfK ?gt_eqF // in rescaled.
  by move: (lt_le_trans scaled rescaled); rewrite ltxx.
have near_U : nbhs a U by move: open_U; rewrite openE=> near; exact: near a a_U.
have [r r0 inside] := (metricType_numDomainType.nbhs_mdistP a U).1 near_U.
have admissible t : t < r -> B a t `<=` U.
  by move=> tr z tz; apply: inside; exact: le_lt_trans tz tr.
have half0 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
have half_r : r/2 < r by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have [d [density _]] := mk2_9_6_stationary_mass_lower
  open_U varifold stationary half0 (admissible _ half_r).
exists d; split=> //.
have one : (1 <= lower_metric_density k mu a)%E.
  apply: (positive_radius_lower_eventual_bound r0)=> t /andP[t0 tr].
  have denominator := metric_ball_density_denominator_positive k t0.
  rewrite /metric_ball_density inver (gt_eqF denominator) (lee_pdivlMr _ _ denominator) mul1e.
  exact: ball_bound t0 (admissible _ tr).
by rewrite density.2 lee_fin in one.
Qed.

Corollary mk2_9_6_support_ball_lower (a : X) (r : R) :
  open U -> is_local_integral_varifold V -> variation U = 0%E ->
  measure_support mu a -> 0 < r -> B a r `<=` U ->
  ((omega * r^+k)%:E <= mu (B a r))%E.
Proof.
move=> open_U integral_V stationary support_a r0 admissible.
have a_U : U a by apply: admissible; rewrite /metric_closed_ball /mkset mdistxx ltW.
have [d [density one]] := mk2_9_6_support_density_lower open_U integral_V stationary a_U support_a.
have [e [value mass_bound]] := mk2_9_6_stationary_mass_lower
  open_U integral_V.1 stationary r0 admissible.
have ed := EFin_inj (partial_function_single_valued value density).
apply: le_trans _ mass_bound; rewrite ed lee_fin -mulrA -[leLHS]mul1r.
apply: (@ler_wpM2r R _ _ _ _ one).
exact: mulr_ge0 (ltW (euclidean_unit_ball_volumeE R k).2) (exprn_ge0 _ (ltW r0)).
Qed.

End DecayStationaryMass.
