(** Kolasiński, Lemma 9.6(2), after the compact restriction used
    in the proof. Read the density on its positive integer strata as
    a real valued partial function. It is measurable, since the strata
    are Borel sets, and hence approximately continuous almost everywhere
    by Federer 2.9.13. At a point of approximate continuity the
    relative mass of the complement of the stratum tends to zero
    through the centred closed balls. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic BorelRegularMeasureUP TopologicalBorel
  MeasureDerivationContext CenteredBallRelations FiniteEuclideanDerivationContext MetricDensities
  MeasureRestriction PartialFunctionUP MeasureDensityPoints DensityMeasurableSets CenteredFiniteDerivateRadiusLimits
  MetricClosedBalls EuclideanBallVolume MetricDensityNumericalBounds
  PositiveRadiusLimits PositiveRadiusLimitBounds ExtendedRealBounds
  MeasurableFunctionUP MeasureApproximateLimitUP MeasureSetDensity
  MeasureCountableClosure MeasurableApproximateContinuity RealMetricBackground
  RealLineSeparability.
From Menne2012 Require Import NaturalDensityStrata.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayDensityStratumPoints.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation C := (@centered_closed_ball_relation R X).
Local Notation B := (@metric_closed_ball R X).
Variable mu : set X -> \bar R.
Local Notation D j := ([set x : X | partial_function_graph (metric_density k mu) x (j%:R : R)%:E]).
Local Notation error a j := (fun r => (mu (B a r `\` D j) / mu (B a r))%E).

(** Source for [mk2_9_6_density_stratum_points]: Kolasiński, proof of
    Lemma 9.6, the deduction of (2) from the approximate continuity of
    the density, with Federer 2.9.13, p. 159. *)
Theorem mk2_9_6_density_stratum_points :
  is_measure mu -> is_borel_regular_measure mu -> (mu setT < +oo)%E ->
  measure_almost_everywhere mu
    [set a | exists j : nat, (0 < j)%N /\ D j a] ->
  measure_almost_everywhere mu
    [set a | exists j : nat, (0 < j)%N /\ D j a /\
      positive_radius_upper_limit (error a j) = 0%E /\
      positive_radius_lower_limit (error a j) = 0%E].
Proof.
move=> measure_mu regular_mu finite_mu positive_integer.
have context := finite_euclidean_centered_derivation_context measure_mu regular_mu finite_mu.
have derivation := derivation_context_measure context.
pose Y := [the metricType R of real_line_metric R].
pose graph (x : X) (y : Y) := exists j : nat, [/\ (0 < j)%N, D j x & y = j%:R].
have single x y z : graph x y -> graph x z -> y = z.
  move=> [j [_ Dj ->]] [i [_ Di ->]].
  by have [->] := partial_function_single_valued Dj Di.
pose theta := @Build_partial_function X Y graph single.
have measurable_D j : measure_measurable mu (D j).
  exact: (@borel_regular_borel_measurable R X mu measure_mu regular_mu (D j)
    (@menne_natural_density_stratum_borel R X mu k derivation j)).
have measurable_theta : is_measure_measurable_function mu theta.
  split.
    apply: (measure_almost_everywhere_mono measure_mu _ positive_integer)=> a [j [j0 Dj]].
    by exists j%:R, j.
  move=> W _.
  have -> : partial_function_preimage theta W =
      \bigcup_(j in [set j : nat | (0 < j)%N /\ W j%:R]) D j.
    apply/seteqP; split=> x.
      by move=> [y [[j [j0 Dj ->]] Wj]]; exists j.
    by move=> [j [j0 Wj] Dj]; exists j%:R; split=> //; exists j.
  exact: (measure_measurable_countable_union measure_mu (countableP _) (fun j _ => measurable_D j)).
have [Q [countable_Q dense_Q]] := real_line_countable_dense R.
have continuous := @measurable_almost_approximately_continuous R X Y mu C Q theta
  context countable_Q dense_Q measurable_theta.
apply: (measure_almost_everywhere_mono measure_mu _ continuous)=> a [y [[j [j0 Da ->]] limit]].
have half : 0 < 1/2 :> R by rewrite divr_gt0 ?ltr01 ?ltr0n.
have close (i : nat) : `|(j%:R : R) - i%:R| < 1/2 -> i = j.
  move=> distance.
  have below : (j%:R : R) - i%:R < 1/2 := le_lt_trans (ler_norm _) distance.
  have above : (i%:R : R) - j%:R < 1/2.
    by apply: le_lt_trans (ler_norm _) _; rewrite distrC.
  have le_ij : (i <= j)%N by rewrite -ltnS -(@ltr_nat R) -natr1; lra.
  have le_ji : (j <= i)%N by rewrite -ltnS -(@ltr_nat R) -natr1; lra.
  by apply/eqP; rewrite eqn_leq le_ij le_ji.
have stratum : partial_function_preimage theta (ball (j%:R : Y) (1/2)) = D j.
  apply/seteqP; split=> x.
    move=> [z [[i [_ Di ->]] near_j]].
    by move: near_j; rewrite /ball /= => /close <-.
  by move=> Dj; exists j%:R; split; [exists j | apply: ballxx].
have good_a : measure_density_complement_zero_points mu C (D j) a.
  have := limit _ (nbhsx_ballx (j%:R : Y) (1/2) half).
  by rewrite stratum.
have [upper lower] := @centered_finite_derivate_radius_limits R X mu
  (measure_restrict mu (~` D j)) a 0 derivation good_a.
exists j; split=> //; split=> //.
have equal : (fun r => ((measure_restrict mu (~` D j)) (B a r) / mu (B a r))%E) = error a j.
  by apply: funext=> r; rewrite /measure_restrict setIC.
by rewrite -equal upper lower.
Qed.

(** The passage from 9.6(2) to (9). The density at the centre
    bounds the normalised mass. Multiply by the vanishing relative
    mass of the complement of the density stratum. *)
Theorem mk2_9_6_density_stratum_small (a : X) (j : nat) (epsilon : R) :
  is_measure mu -> (mu setT < +oo)%E -> 0 < epsilon -> D j a ->
  positive_radius_upper_limit (error a j) = 0%E ->
  exists d : R, 0 < d /\ forall r, 0 < r < d ->
    (mu (B a r `\` D j) < (epsilon*r^+k)%:E)%E.
Proof.
move=> measure_mu finite_mu epsilon0 density limit_error.
pose mass_scale := (j%:R+1)*euclidean_unit_ball_volume R k.
have mass_scale0 : 0 < mass_scale.
  have index_pos : 0 < (j%:R+1:R).
    by apply: lt_le_trans ltr01 _; rewrite addrC lerDl ler0n.
  exact: mulr_gt0 index_pos (@euclidean_unit_ball_volumeE R k).2.
pose tolerance := epsilon/mass_scale.
have tolerance0 : 0 < tolerance := divr_gt0 epsilon0 mass_scale0.
have error_bound : (positive_radius_upper_limit (error a j) < tolerance%:E)%E.
  by rewrite limit_error lte_fin.
have density_bound : (upper_metric_density k mu a < (j%:R+1:R)%:E)%E.
  by rewrite density.1 lte_fin ltrDl.
have [d1 [d1_0 error_small]] := (@positive_radius_upper_lt_iff R (error a j) tolerance%:E).1 error_bound.
have [d2 [d2_0 mass_small]] := (@positive_radius_upper_lt_iff R (metric_ball_density k mu a) (j%:R+1:R)%:E).1 density_bound.
exists (Num.min d1 d2); split; first by rewrite lt_min d1_0 d2_0.
move=> r /andP[r0 small_r].
move: small_r; rewrite lt_min=> /andP[r_d1 r_d2].
have r1 : 0 < r < d1 by rewrite r0 r_d1.
have r2 : 0 < r < d2 by rewrite r0 r_d2.
have fine_error : (error a j r < tolerance%:E)%E :=
  le_lt_trans (extended_real_sup_upper (ex_intro _ r (conj r1 erefl))) error_small.
have ball_density_bound : (metric_ball_density k mu a r <= (j%:R+1:R)%:E)%E.
  apply: ltW (le_lt_trans _ mass_small).
  exact: extended_real_sup_upper (ex_intro _ r (conj r2 erefl)).
have bound := metric_ball_density_value_bound r0 ball_density_bound.
rewrite mulrA -/mass_scale in bound.
have Emin : B a r `\` D j `<=` B a r by move=> x [].
case: (eqVneq (mu (B a r)) 0%E) => [null_ball | nonzero].
  rewrite (measure_null_subset measure_mu Emin null_ball) lte_fin.
  exact: mulr_gt0 epsilon0 (exprn_gt0 k r0).
have finite_ball : mu (B a r) \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative measure_mu _.
  exact: le_lt_trans (measure_mono measure_mu (subsetT (B a r))) finite_mu.
have mass0 : 0 < fine (mu (B a r)).
  have mass_positive : (0 < mu (B a r))%E.
    by rewrite lt_neqAle (measure_nonnegative measure_mu _) andbT eq_sym.
  by move: mass_positive; rewrite -(fineK finite_ball) lte_fin.
rewrite -(fineK finite_ball) lee_fin in bound.
rewrite -(fineK finite_ball) inver (gt_eqF mass0) (lte_pdivrMr _ _ mass0) -EFinM in fine_error.
have product := @ler_wpM2l R tolerance (ltW tolerance0) _ _ bound.
have exact_value : tolerance*(mass_scale*r^+k) = epsilon*r^+k.
  by rewrite /tolerance mulrA divfK ?gt_eqF.
by apply: lt_le_trans fine_error _; rewrite lee_fin -exact_value.
Qed.

End DecayDensityStratumPoints.
