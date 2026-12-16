(** Menne (2010), proof of Lemma 3.15(6), p. 396.
    Outside the closure of Y, grow an inset ball until its full and
    missing volumes agree. By (5), omitting the closure difference
    leaves the same measure estimates for H. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls CoveringFamilyUP
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume MeasureUP MeasureBasic.
From Menne2012 Require Import ShiftedDefectBalls ShiftedDefectVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HalfBalls.
Variables (R : realType) (n : nat).
Local Notation X := [the metricType R of inner_metric_space (@euclidean_inner_productP R n)].
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation alpha := (euclidean_unit_ball_volume R n).
Local Notation Ball := (@metric_closed_ball R X).
Variables (a z : X) (r u : R) (Y : set X).
Local Notation base := (Ball a r).
Local Notation B := (menne_shifted_defect_ball z a r).
Local Notation M := (fun A => menne_shifted_defect_volume z a r A).

(** The radii are at most u*r, with u = lambda/6 in (6). *)
Theorem menne_3_15_half_ball :
  0 < r -> 0 < u <= 1 -> base z -> ~ closure Y z -> measure_measurable L Y ->
  (L (base `\` Y) <= ((1/2)*alpha*(u*r)^+n)%:E)%E ->
  exists t, 0 < t <= u /\ B t z /\ B t `<=` base /\
    L (B t `&` Y) = L (B t `\` Y) /\ (0 < L (B t `&` Y))%E.
Proof.
move=> r0 /andP [u0 u1] z_base not_closure meas_Y small_defect.
have [e [e0 outside]] : exists e : R, 0 < e /\ forall y, mdist z y < e -> ~ Y y.
  have open_outside : open (~` closure Y) by rewrite openC; exact: closed_closure.
  have U : nbhs z (~` closure Y) := open_nbhs_nbhs (conj open_outside not_closure).
  have [e e0 small] := (metricType_numDomainType.nbhs_mdistP z _).1 U.
  by exists e; split=> // y hy Yy; exact: (small y hy) (subset_closure Yy).
pose t0 := Num.min u (e/(4*r)).
have t00 : 0 < t0 by rewrite /t0 lt_min u0 divr_gt0 ?mulr_gt0 ?ltr0n.
have t0u : t0 <= u by rewrite /t0 ge_min lexx.
have t0e : t0 <= e/(4*r) by rewrite /t0 ge_min lexx orbT.
have prepare t : 0 <= t -> t <= u -> B t `<=` base.
  by move=> _ tu; exact: (@menne_shifted_ball_within_base R n z a r z_base t (le_trans tu u1)).
have goes_near y : B t0 y -> mdist z y < e.
  move=> hy; pose c := (z+t0*:(a-z) : X).
  have hz : mdist c z <= t0*r := @menne_shifted_ball_contains_x R n z a r z_base t0 (ltW t00).
  have hy' : mdist c y <= t0*r := hy.
  have h := le_trans (metric_triangle z c y) (lerD (ltac:(by rewrite metric_sym) : mdist z c <= t0*r) hy').
  have hf : t0*r+t0*r < e.
    move: t0e; rewrite ler_pdivlMr ?mulr_gt0 ?ltr0n //; nra.
  exact: le_lt_trans h hf.
have measure_L := @euclidean_lebesgue_is_measure R n.
have ball_volume t (nonnegative_t : 0 <= t) : L (B t) = (alpha*(t*r)^+n)%:E.
  exact (@euclidean_closed_ball_normalized_volume R n _ _ (mulr_ge0 nonnegative_t (ltW r0))).
have finite t (nonnegative_t : 0 <= t) S : S `<=` B t -> L S \is a fin_num.
  move=> sub; rewrite (ge0_fin_numE (measure_nonnegative measure_L S)).
  apply: le_lt_trans (measure_mono measure_L sub) _.
  by rewrite ball_volume // ltey.
have split_volume t (nonnegative_t : 0 <= t) : M Y t + M (~` Y) t = alpha*(t*r)^+n.
  have h := meas_Y (B t).
  have fin_Y := finite t nonnegative_t (Y `&` B t) (@subIsetr X Y (B t)).
  have fin_not := finite t nonnegative_t (B t `\` Y) (fun _ hx => hx.1).
  rewrite ball_volume // [B t `&` Y]setIC -(fineK fin_Y) -(fineK fin_not) -EFinD in h.
  rewrite /M /menne_shifted_defect_volume !max_r // (setIC (~`Y) (B t)).
  exact: esym (EFin_inj h).
pose f (t : R^o) : R^o := M Y t - M (~` Y) t.
have f_cont : continuous f.
  move=> t; apply: (@continuousB R R^o R^o (M Y) (M (~` Y)) t).
  - exact: (@menne_shifted_defect_volume_continuous R n z a r z_base Y t).
  - exact: (@menne_shifted_defect_volume_continuous R n z a r z_base (~` Y) t).
have f_start : f t0 <= 0.
  have empty : Y `&` B t0 = set0.
    by apply/seteqP; split=> y // [hy By]; exact: (@outside y (@goes_near y By) hy).
  have sum := split_volume t0 (ltW t00).
  have vol_pos : 0 < alpha*(t0*r)^+n.
    by rewrite mulr_gt0 ?exprn_gt0 ?mulr_gt0 //; exact: (euclidean_unit_ball_volumeE R n).2.
  have start : M Y t0 = 0.
    by rewrite /M /menne_shifted_defect_volume max_r ?ltW // empty (measure_empty measure_L) fine0.
  rewrite /f start in sum *; lra.
have f_end : 0 <= f u.
  have hcut : (B u `&` ~`Y) `<=` (base `\` Y).
    by move=> y [hy not_y]; split=> //; exact: prepare _ (ltW u0) (lexx _) _ hy.
  have mass := le_trans (measure_mono measure_L hcut) small_defect.
  have fin := finite u (ltW u0) (B u `&` ~`Y) (@subIsetl X (B u) (~`Y)).
  rewrite -(fineK fin) lee_fin setIC in mass.
  have rhsE : 1/2*alpha*(u*r)^+n = (alpha*(u*r)^+n)/2.
    by rewrite mul1r -mulrA [2^-1 * _]mulrC.
  rewrite rhsE in mass.
  have sum := split_volume u (ltW u0).
  have eM : M (~`Y) u = fine (L ((~`Y) `&` B u)).
    by rewrite /M /menne_shifted_defect_volume max_r ?ltW.
  rewrite -eM in mass; rewrite /f; lra.
have range : Num.min (f t0) (f u) <= 0 <= Num.max (f t0) (f u).
  by rewrite ge_min le_max f_start f_end orbT.
have [t /andP [t0t tu] ft] := @IVT R f t0 u 0 t0u (continuous_subspaceT f_cont) range.
change (is_true (t <= u)) in tu.
have t_pos := lt_le_trans t00 t0t.
exists t; split; first by rewrite t_pos tu.
split; first exact: (@menne_shifted_ball_contains_x R n z a r z_base t (ltW t_pos)).
split; first exact: prepare _ (ltW t_pos) tu.
have fin_tY := finite t (ltW t_pos) (Y `&` B t) (@subIsetr X Y (B t)).
have fin_tC := finite t (ltW t_pos) (B t `\` Y) (fun _ hx => hx.1).
have simple : M Y t = fine (L (Y `&` B t)) /\ M (~`Y) t = fine (L (B t `\` Y)).
  by rewrite /M /menne_shifted_defect_volume !max_r ?ltW // (setIC (~`Y) (B t)).
have f_eq : M Y t = M (~`Y) t by apply/eqP; rewrite -subr_eq0; apply/eqP.
split.
- by rewrite setIC -(fineK fin_tY) -(fineK fin_tC) -simple.1 -simple.2 f_eq.
- rewrite setIC -(fineK fin_tY) lte_fin -simple.1.
  have sum := split_volume t (ltW t_pos).
  have vol_pos : 0 < alpha*(t*r)^+n.
    by rewrite mulr_gt0 ?exprn_gt0 ?mulr_gt0 //; exact: (euclidean_unit_ball_volumeE R n).2.
  lra.
Qed.

End HalfBalls.
