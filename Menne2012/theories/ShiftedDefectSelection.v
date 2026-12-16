(** Menne (2012), proof of Lemma 5.7(7), p. 31.
    Take a short-fibre density point and move the ball centre
    along the segment to the base centre as its radius grows.
    At a small radius the short fibres occupy most of the ball.
    Continuity gives a ball with positive full-fibre volume
    bounded by half its short-fibre volume. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology normedtype lra ring.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  MeasureUP MeasureBasic PartialFunctionUP MeasureSetDensity CenteredBallRelations
  EuclideanZeroDensitySmallMass.
From Menne2012 Require Import ShiftedDefectBalls ShiftedDefectVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShiftedDefectSelection.
Variables (R : realType) (m : nat).
Local Notation X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R m)].
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation alpha := (euclidean_unit_ball_volume R m).
Variables (x c : X) (r : R) (full short : set X).
Local Notation B := (menne_shifted_defect_ball x c r).
Local Notation Volume t := (alpha * (t*r)^+m).
Local Notation F := (menne_shifted_defect_volume x c r full).
Local Notation S := (menne_shifted_defect_volume x c r short).

Theorem menne_shifted_defect_ball_selection :
  0 < r -> metric_closed_ball c r x ->
  full `<=` ~` short ->
  partial_function_graph (measure_set_density mu (@centered_closed_ball_relation R X)
    (~` short)) x 0%E ->
  (forall t, 0 <= t <= 1 -> F t + S t = Volume t) ->
  0 < F 1 ->
  exists t, 0 < t <= 1 /\
    B t x /\ B t `<=` metric_closed_ball c r /\
    0 < F t <= S t/2.
Proof.
move=> positive_r in_base disjoint density_short partition positive_full.
pose h (t : R^o) : R^o := F t-S t/2.
have continuity_h : continuous h.
  move=> t.
  apply: (@continuousB R R^o R^o F (fun y => S y/2) t).
  - exact (@menne_shifted_defect_volume_continuous R m x c r in_base full t).
  - apply: (@continuousM R R^o S (fun _ => (2 : R)^-1) t).
    + exact (@menne_shifted_defect_volume_continuous R m x c r in_base short t).
    + exact: cst_continuous.
have qpos : 0 < (2:R)^+m by rewrite exprn_gt0 ?ltr0n.
pose budget := ((2:R)^+m)^-1 / 4.
have positive_budget : 0 < budget by rewrite /budget divr_gt0 ?invr_gt0 ?ltr0n.
have [d [dp hsmall]] := euclidean_zero_density_small_mass density_short positive_budget.
pose t0 := Num.min (1/2) (d/(4*r)).
have positive_t0 : 0 < t0.
  rewrite /t0 lt_min !divr_gt0 ?ltr01 ?ltr0n //; lra.
have half_t0 : t0 <= 1/2 by rewrite /t0 ge_min lexx.
have t0_le1 : t0 <= 1.
  apply: le_trans half_t0 _; lra.
have t0_part : 0 <= t0 <= 1 by rewrite ltW ?t0_le1.
have two_r_positive : 0 < 2*(t0*r) by rewrite !mulr_gt0 ?ltr0n.
have two_r_small : 2*(t0*r) < d.
  have hdiv : t0 <= d/(4*r) by rewrite /t0 ge_min lexx orbT.
  move: hdiv; rewrite ler_pdivlMr ?mulr_gt0 ?ltr0n //; nra.
have ball_comparison : B t0 `<=` metric_closed_ball x (2*(t0*r)).
  move=> z hz.
  pose a := (x+t0*:(c-x) : X).
  have x_bound : mdist a x <= t0*r :=
    menne_shifted_ball_contains_x in_base (ltW positive_t0).
  have z_bound : mdist a z <= t0*r := hz.
  have tri := metric_triangle x a z.
  rewrite (metric_sym x a) in tri.
  have distance_bound := le_trans tri (lerD x_bound z_bound).
  change (mdist x z <= 2*(t0*r)); lra.
have positive_vol t : 0 < t -> 0 < Volume t.
  move=> pt; rewrite mulr_gt0 //; first exact: (euclidean_unit_ball_volumeE R m).2.
  by rewrite exprn_gt0 // mulr_gt0.
have bound_full : F t0 < Volume t0/4.
  have small := hsmall _ two_r_positive two_r_small.
  rewrite euclidean_closed_ball_normalized_volume ?ltW // in small.
  have mass_bound : (mu (full `&` B t0) <
      budget%:E * (alpha*(2*(t0*r))^+m)%:E)%E.
    apply: le_lt_trans _ small.
    apply: (@measure_mono R X mu (euclidean_lebesgue_is_measure R m)).
    by move=> z [zfull zball]; split; [exact: disjoint z zfull | exact: ball_comparison z zball].
  have scale : budget * (alpha*(2*(t0*r))^+m) = Volume t0/4.
    rewrite /budget exprMn.
    field; by rewrite (gt_eqF qpos).
  rewrite -EFinM scale in mass_bound.
  have finite : mu (full `&` B t0) \is a fin_num.
    by rewrite (ge0_fin_numE (measure_nonnegative (euclidean_lebesgue_is_measure R m) _))
      (lt_trans mass_bound (ltry _)).
  rewrite /menne_shifted_defect_volume max_r ?ltW //.
  by move: mass_bound; rewrite -(fineK finite) lte_fin.
have nonpositive_start : h t0 <= 0.
  have e := partition t0 t0_part.
  have v := positive_vol t0 positive_t0.
  rewrite /h; lra.
have [end_nonpositive|end_positive] := leP (h 1) 0.
- exists 1; split; first by rewrite ltr01 lexx.
  split; first exact (@menne_shifted_ball_contains_x R m x c r in_base 1 ler01).
  split; first exact (@menne_shifted_ball_within_base R m x c r in_base 1 (lexx _)).
  apply/andP; split=> //.
  by move: end_nonpositive; rewrite /h subr_le0.
have value_range : Num.min (h t0) (h 1) <= 0 <= Num.max (h t0) (h 1).
  by rewrite ge_min le_max nonpositive_start (ltW end_positive) orbT.
have [t t_bounds zero] := @IVT R h t0 1 0 t0_le1 (continuous_subspaceT continuity_h)
  value_range.
have /andP [t_lower t_upper] : t0 <= t <= 1 := t_bounds.
have tp := lt_le_trans positive_t0 t_lower.
have t01 : 0 <= t <= 1 by rewrite (ltW tp) t_upper.
exists t; split; first by rewrite tp t_upper.
split; first exact (@menne_shifted_ball_contains_x R m x c r in_base t (ltW tp)).
split; first exact (@menne_shifted_ball_within_base R m x c r in_base t t_upper).
have volume_eq := partition t t01.
have v := positive_vol t tp.
apply/andP; split; move: zero; rewrite /h; lra.
Qed.

End ShiftedDefectSelection.
