(** Menne (2010), proof of Lemma 3.15(3), pp. 393–394.
    Enclose a short-fibre density point in one of the nested balls
    on which the full-fibre volume is positive and at most half the
    short-fibre volume. Apply the mass lower bound and coarea there. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra ring.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  CoveringFamilyUP EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  MeasureUP MeasureBasic MeasureSplit MeasureAlmostBasic PartialFunctionUP MeasureSetDensity CenteredBallRelations
  EuclideanApproximateContext MeasureDensityPoints DensityMeasurableSets.
From Menne2012 Require Import ShiftedDefectBalls ShiftedDefectVolume ShiftedDefectSelection
  Approximation315ShortBallCost.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShortBall.
Variables (R : realType) (n Q : nat).
Local Notation X := [the metricType R of inner_metric_space (@euclidean_inner_productP R n)].
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation alpha := (euclidean_unit_ball_volume R n).
Local Notation Ball := (@metric_closed_ball R X).
Variables (a : X) (r c : R).
Local Notation base := (Ball a r).
Variables (full short N : set X).
Variables (big bad : set X -> \bar R).
Local Notation good := [set z | short z /\ partial_function_graph
  (measure_set_density L (@centered_closed_ball_relation R X) (~` short)) z 0%E].

(** The exceptional points of the short-fibre set have zero Lebesgue
    measure by Federer 2.9.11. *)
Lemma menne_3_15_short_density_points :
  measure_measurable L short -> L (short `\` good) = 0%E.
Proof.
move=> measurable_short.
have h := (density_complement_zero_points_conclusions short
  (euclidean_approximate_context R n)).2.2.2.1 measurable_short.
apply: (measure_null_subset (@euclidean_lebesgue_is_measure R n) _ h).
by move=> z [in_short not_good]; split=> // hz; apply: not_good.
Qed.

(** The covering assertion in the proof of (3). The mass premise is
    the use of Lemma 3.11 for the shifted full fibre. *)
Theorem menne_3_15_short_ball :
  0 < r -> 0 <= c -> (0 < Q)%N -> Q%:R - 1/2 <= c*(Q%:R - 1/4) ->
  full `<=` base -> short `<=` base -> full `<=` ~` short ->
  measure_measurable L full -> L N = 0%E -> base `<=` full `|` short `|` N ->
  (0 < L full)%E ->
  (forall zeta t, 0 < t <= r -> Ball zeta t `<=` base ->
    (0 < L (full `&` Ball zeta t))%E ->
    (((Q%:R-1/4)*alpha*t^+n)%:E <= big (Ball zeta t))%E) ->
  (forall W : set X,
    (0 <= big W < +oo)%E /\ (0 <= bad W < +oo)%E /\
    (c%:E * big W <= bad W + ((Q%:R : R)%:E)*L (full `&` W) +
      ((Q.-1%:R : R)%:E)*L (short `&` W))%E) ->
  forall z, good z -> exists zeta t, 0 < t <= r /\ Ball zeta t z /\ Ball zeta t `<=` base /\
    (L (Ball zeta (5*t)) <= ((6*(5:R)^+n)%:E)*bad (Ball zeta t))%E.
Proof.
move=> r0 c0 Q0 prefer full_base short_base disjoint measurable_full null_N cover full_pos lower coarea.
move=> z [z_short density_z].
have z_base := short_base z z_short.
pose B := menne_shifted_defect_ball z a r.
pose F := menne_shifted_defect_volume z a r full.
pose S := menne_shifted_defect_volume z a r short.
have measure_L := @euclidean_lebesgue_is_measure R n.
have finite_in_ball W x t : 0 <= t -> W `<=` Ball x t -> L W \is a fin_num.
  move=> t0 sub_W; rewrite (ge0_fin_numE (measure_nonnegative measure_L W)).
  apply: le_lt_trans (measure_mono measure_L sub_W) _.
  by rewrite euclidean_closed_ball_normalized_volume // ltey.
have finite_ball t W : 0 <= t -> L (W `&` B t) \is a fin_num.
  move=> t0; exact: (finite_in_ball _ _ _ (mulr_ge0 t0 (ltW r0)) (@subIsetr X W (B t))).
have partition t : 0 <= t <= 1 -> F t + S t = alpha * (t*r)^+n.
  move=> /andP [t0 t1].
  have t_base := menne_shifted_ball_within_base z_base t1.
  have cutE : L (B t `\` full) = L (short `&` B t).
    apply/eqP; rewrite eq_le; apply/andP; split.
    - have sub_cut : (B t `\` full) `<=` (short `&` B t) `|` N.
        move=> x [Bx not_full]; have [[fx|sx]|nx] := cover x (t_base x Bx).
        + by exfalso; exact: not_full fx.
        + by left.
        + by right.
      have h := @measure_binary_cover R X L measure_L _ _ _ sub_cut.
      by rewrite null_N adde0 in h.
    - apply: (@measure_mono R X L measure_L)=> x [sx Bx]; split=> // fx.
      exact: (@disjoint x fx sx).
  have h := measurable_full (B t).
  have volume : L (B t) = (alpha * (t*r)^+n)%:E.
    exact (@euclidean_closed_ball_normalized_volume R n _ _ (mulr_ge0 t0 (ltW r0))).
  rewrite cutE setIC volume in h.
  rewrite /F /S /menne_shifted_defect_volume !max_r //.
  rewrite -(fineK (finite_ball t full t0)) -(fineK (finite_ball t short t0)) -EFinD in h.
  exact: esym (EFin_inj h).
have B1 : B 1 = base.
  by rewrite /B /menne_shifted_defect_ball scale1r addrC subrK mul1r.
have F1 : 0 < F 1.
  rewrite /F /menne_shifted_defect_volume max_r ?ler01 // -/B B1 (setIidl full_base).
  have hf := finite_in_ball full _ _ (ltW r0) full_base.
  by move: full_pos; rewrite -(fineK hf) lte_fin.
have [u [/andP [u0 u1] [in_ball [contained /andP [full_mass ratio]]]]] :=
  @menne_shifted_defect_ball_selection R n z a r full short r0 z_base disjoint density_z partition F1.
pose zeta := (z + u *: (a-z) : X).
pose t := u*r.
have t0 : 0 < t by rewrite /t mulr_gt0.
have tr : t <= r by move: (ler_wpM2r (ltW r0) u1); rewrite mul1r.
have B_u : B u = Ball zeta t by [].
exists zeta, t; split; first by rewrite t0 tr.
rewrite -B_u; split; first exact: in_ball.
split; first exact: contained.
rewrite B_u.
have fullE : F u = fine (L (full `&` B u)).
  by rewrite /F /menne_shifted_defect_volume max_r ?ltW.
have shortE : S u = fine (L (short `&` B u)).
  by rewrite /S /menne_shifted_defect_volume max_r ?ltW.
have full_posE : (0 < L (full `&` B u))%E.
  by rewrite -(fineK (finite_ball u full (ltW u0))) lte_fin -fullE.
have t_range : 0 < t <= r by rewrite t0 tr.
have mass := lower zeta t t_range (ltac:(by rewrite -B_u))
  (ltac:(by rewrite -B_u)).
have [/andP [mass0 mass_finite] [/andP [bad0 bad_finite] coarea_u]] := coarea (B u).
have bigE := fineK (ltac:(by rewrite ge0_fin_numE) : big (B u) \is a fin_num).
have badE := fineK (ltac:(by rewrite ge0_fin_numE) : bad (B u) \is a fin_num).
have q_pred : (Q.-1%:R : R) = Q%:R - 1.
  by rewrite -subn1 natrB ?subn0.
rewrite -B_u -bigE lee_fin in mass.
rewrite -bigE -badE -(fineK (finite_ball u full (ltW u0)))
  -(fineK (finite_ball u short (ltW u0))) -fullE -shortE
  -!EFinM -!EFinD q_pred lee_fin in coarea_u.
have vol5 := @euclidean_closed_ball_normalized_volume R n zeta (5*t)
  (mulr_ge0 (ler0n R 5) (ltW t0)).
rewrite vol5 -B_u -badE -EFinM lee_fin.
have -> : alpha*(5*t)^+n = (5:R)^+n*(alpha*t^+n) by rewrite exprMn; ring.
apply: (@menne_3_15_short_ball_cost R Q n c (alpha*t^+n) (F u) (S u)
  (fine (bad (B u))) (fine (big (B u)))).
- by rewrite mulr_ge0 ?exprn_ge0 ?ltW //; exact: (euclidean_unit_ball_volumeE R n).2.
- have u_range : 0 <= u <= 1 by rewrite ltW ?u1.
  exact: esym (partition u u_range).
- exact: ratio.
- exact: c0.
- exact: prefer.
- by rewrite mulrA.
- exact: coarea_u.
Qed.

End ShortBall.
