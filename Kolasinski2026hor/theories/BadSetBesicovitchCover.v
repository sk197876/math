(** MK2, proof of Lemma 8.2(r). Apply Federer 2.8.9 and 2.8.14
    to the closed balls witnessing the variation or squared tilt
    inequality. Sum within the disjoint families and then over
    the finitely many families. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets cardinality reals constructive_ereal topology lra ring.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  EuclideanDirectionalLimitation DirectionalLimitationUP DirectionalLimitationLaws
  EuclideanMetricSeparability MetricSubsetSeparability DisjointDenseBallFamilies
  CoveringFamilyUP CenteredBallCoverUP CenteredBallCover
  MeasureUP MeasureBasic BorelRegularMeasureUP TopologicalBorel
  FiniteColouredCoverComparison RealPower PowerCoverDensityScalars.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BadSetBesicovitchCover.
Variables (R : realType) (n : nat).
Local Notation X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R n)].
Local Notation Ball := (@metric_closed_ball R X).

Theorem mk2_8_2_besicovitch_mass_bounds :
  exists N : nat, (0 < N)%N /\
    forall (mu nu : set X -> \bar R) (A W : set X) (r c beta : R),
      is_measure mu -> is_measure nu -> is_borel_regular_measure nu ->
      0 < r -> 0 <= c -> 1 <= beta -> (nu W < +oo)%E ->
      (forall a, A a -> exists t, 0 < t < r /\
        Ball a t `<=` W /\
        (mu (Ball a t) <= (c * real_power (fine (nu (Ball a t))) beta)%:E)%E) ->
      (mu A <= (N%:R * c * real_power (fine (nu W)) beta)%:E)%E.
Proof.
have eta_range : (0 < (1/3 : R) <= 1/3) by rewrite divr_gt0 ?ltr0n ?ltr01 ?lexx.
have [zeta directional] := @euclidean_directional_limitation R n (1/3) eta_range.
pose N := (2*zeta+1)%N.
exists N; split; first by rewrite /N addn1.
move=> mu nu A W r c beta hm hn hn_regular rp cn beta_ge1 finite_W witness.
pose F := [set B : set X | exists a t, A a /\ 0 < t < r /\
  B = Ball a t /\ B `<=` W /\ (mu B <= (c * real_power (fine (nu B)) beta)%:E)%E].
have centred : has_small_centered_balls r F A.
  move=> a ha; have [t [ht [within cost]]] := witness a ha.
  by exists t; split=> //; exists a, t.
have dir_A : is_directionally_limited_at A +oo%E (1/3) zeta :=
  directional_limit_subset (subsetT A) directional.
have radius_lt : (r%:E < (1/2 : R)%:E * +oo)%E.
  by rewrite mulry gtr0_sg ?mul1e ?ltry // divr_gt0 ?ltr0n ?ltr01.
have [G cover] := small_centered_balls_finite_disjoint_cover dir_A rp radius_lt centred.
have contained i B : G i B -> B `<=` W.
  by move=> h; have [a [t [_ [_ [_ [inside _]]]]]] := finite_ball_cover_members cover h.
have separable_A := @metric_subset_separable R X A (@euclidean_metric_separable R n).
have count_G (i : 'I_N) : countable (G i).
  refine (@separable_centered_disjoint_balls_countable R X A (G i)
    separable_A _ (@finite_ball_cover_disjoint X F A N G cover i)).
  move=> B hB.
  have [a [t [ha [/andP [tp _] [e _]]]]] := finite_ball_cover_members cover hB.
  by exists a, t.
have meas_G i B : G i B -> measure_measurable nu B.
  move=> hB.
  have [a [t [_ [_ [-> _]]]]] := finite_ball_cover_members cover hB.
  apply: (@borel_regular_borel_measurable R X nu hn hn_regular).
  exact: (closed_borel_set (@metric_closed_ball_closed R X a t)).
have W0 := measure_nonnegative hn W.
have Wfin : nu W \is a fin_num by rewrite (ge0_fin_numE W0).
pose scale := c * real_power (fine (nu W)) (beta-1).
have scale0 : 0 <= scale by apply: mulr_ge0 cn (real_power_nonnegative _ _).
have b0 : 0 <= beta-1 by rewrite subr_ge0.
have split_power x : 0 <= x -> real_power x beta = x * real_power x (beta-1).
  move=> hx.
  have exponent : 1 + (beta-1) = beta by ring.
  have compare := @real_power_nonnegative_exponents_add R x 1 (beta-1) hx ler01 b0.
  by rewrite exponent (real_power_one_exponent hx) in compare.
have cell i B : G i B -> (mu B <= scale%:E * nu B)%E.
  move=> hB.
  have [a [t [_ [_ [_ [_ cost]]]]]] := finite_ball_cover_members cover hB.
  have B_W := measure_mono hn (contained i B hB).
  have B0 := measure_nonnegative hn B.
  have Bfin : nu B \is a fin_num by rewrite (ge0_fin_numE B0) (le_lt_trans B_W finite_W).
  have fB0 : 0 <= fine (nu B) by move: B0; rewrite -(fineK Bfin) lee_fin.
  have fBW : fine (nu B) <= fine (nu W).
    by move: B_W; rewrite -(fineK Bfin) -(fineK Wfin) lee_fin.
  apply: le_trans cost _.
  have scaled_B : (scale%:E * nu B = (scale * fine (nu B))%:E)%E.
    have product := congr1 (fun mass => (scale%:E * mass)%E) (fineK Bfin).
    by move: product; rewrite -EFinM=> <-.
  rewrite scaled_B lee_fin (split_power _ fB0).
  have monotone : real_power (fine (nu B)) (beta-1) <= real_power (fine (nu W)) (beta-1).
    have [positive|nonpositive] := ltP 0 (beta-1).
    - exact: real_power_monotone fB0 fBW positive.
    - have zero : beta-1 = 0 by apply/eqP; rewrite eq_le nonpositive b0.
      by rewrite zero !real_power_zero_exponent.
  rewrite /scale !mulrA (mulrAC c (real_power (fine (nu W)) (beta-1))).
  exact (ler_wpM2l (mulr_ge0 cn fB0) monotone).
have bound := @finite_coloured_cover_comparison_bound R X [the finType of 'I_N]
  nu mu A W G scale hn hm scale0 finite_W count_G
  (finite_ball_cover_disjoint cover) contained meas_G cell (finite_ball_cover_covers cover).
have fW0 : 0 <= fine (nu W) by move: W0; rewrite -(fineK Wfin) lee_fin.
have factors : N%:R * scale * fine (nu W) = N%:R * c * real_power (fine (nu W)) beta.
  rewrite split_power // /scale; ring.
by move: bound; rewrite card_ord -(fineK Wfin) -EFinM factors.
Qed.

End BadSetBesicovitchCover.
