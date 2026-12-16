(** Menne (2010), proof of Lemma 3.15(6), p. 398, and Menne
    (2012), proof of Lemma 5.7(8), p. 35. A slightly enlarged inset
    ball has more measure than the missing base. Select a full point
    inside it where the height is bounded by the essential supremum. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanClosedBallVolume CoveringFamilyUP MeasureUP MeasureBasic MeasureSplit StieltjesContinuityPoints
  MeasureAlmostUP MeasureAlmostBasic RealPower RealPowerNaturalHausdorff.
From Menne2012 Require Import ShiftedDefectBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EssentialHeight.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n.+1)).
Local Notation L := (@euclidean_lebesgue_measure R n.+1).
Local Notation alpha := (euclidean_unit_ball_volume R n.+1).
Local Notation B := (@metric_closed_ball R X).
Variables (a : X) (r u : R) (Y G : set X).
Local Notation base := (B a r).
Local Notation m := (L (base `\` Y)).
Local Notation rho := (real_power (fine m / alpha) (n.+1%:R)^-1).

Theorem menne_3_15_near_essential_point :
  0 < r -> 0 < u <= 1 -> measure_measurable L Y ->
  (m <= ((1/2)*alpha*(u*r)^+n.+1)%:E)%E ->
  measure_almost_everywhere_on L Y G ->
  forall z, base z -> forall delta : R, 0 < delta ->
  exists y, Y y /\ G y /\ mdist z y <= 2*(u*r) /\ mdist z y <= 2*rho+delta.
Proof.
move=> r0 /andP [u0 u1] meas_Y small null z z_base delta delta0.
have hL := @euclidean_lebesgue_is_measure R n.+1.
have alpha0 := (euclidean_unit_ball_volumeE R n.+1).2.
have radius0 : 0 < u*r by rewrite mulr_gt0.
have fin_m : m \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hL _)).
  exact: le_lt_trans small (ltry _).
have m0 : 0 <= fine m by rewrite -lee_fin (fineK fin_m); exact: measure_nonnegative hL _.
have ratio0 : 0 <= fine m / alpha := divr_ge0 m0 (ltW alpha0).
have rho0 : 0 <= rho := real_power_nonnegative _ _.
have n0 : 0 < (n.+1%:R : R) by rewrite ltr0n.
have power : rho^+n.+1 = fine m / alpha.
  rewrite -real_power_natural_exponent // real_power_positive_iterate ?invr_gt0 //.
  by rewrite mulVf ?gt_eqF // real_power_one_exponent.
have half : fine m <= (1/2)*alpha*(u*r)^+n.+1.
  by move: small; rewrite -(fineK fin_m) lee_fin.
have volume0 : 0 < alpha*(u*r)^+n.+1 by rewrite mulr_gt0 ?exprn_gt0.
have less : fine m < alpha*(u*r)^+n.+1.
  apply: le_lt_trans half _.
  have inv_two : (1/2:R) < 1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
  have scaled : (1/2)*(alpha*(u*r)^+n.+1) < 1*(alpha*(u*r)^+n.+1).
    by rewrite (ltr_pM2r volume0).
  rewrite -mulrA.
  by move: scaled; rewrite [1 * (alpha * _)]mul1r.
have rho_u : rho < u*r.
  apply: contrapT=> /negP; rewrite -leNgt=> hr.
  have compare : (u*r)^+n.+1 <= rho^+n.+1.
    apply: lerXn2r; last exact: hr.
    - by rewrite nnegrE ltW.
    - by rewrite nnegrE.
  move: compare; rewrite power ler_pdivlMr //.
  by rewrite mulrC leNgt less.
pose s := Num.min (u*r) (rho+delta/4).
have rhos : rho < s by rewrite /s lt_min rho_u ltrDl divr_gt0 ?ltr0n.
have s0 := le_lt_trans rho0 rhos.
have su : s <= u*r by rewrite /s ge_min lexx.
have sdelta : s <= rho+delta/4 by rewrite /s ge_min lexx orbT.
pose t := s/r.
have t0 : 0 <= t by rewrite /t divr_ge0 ?ltW.
have tr : t*r = s by rewrite /t divfK ?gt_eqF.
have tu : t <= u by rewrite ler_pdivrMr.
pose E := menne_shifted_defect_ball z a r t.
have E_sub : E `<=` base := @menne_shifted_ball_within_base R n.+1 z a r z_base t (le_trans tu u1).
have E_volume : L E = (alpha*s^+n.+1)%:E.
  rewrite /E /menne_shifted_defect_ball tr.
  exact: euclidean_closed_ball_normalized_volume _ (ltW s0).
have volume_larger : (m < L E)%E.
  rewrite E_volume -(fineK fin_m) lte_fin mulrC -ltr_pdivrMr // -power.
  by rewrite (ltrXn2r _ rho0 rhos).
have contained : E `<=` (E `&` Y `&` G) `|` ((Y `\` G) `|` (base `\` Y)).
  move=> x Ex.
  case: (pselect (Y x))=> hy; last by right; right; split; [exact: E_sub _ Ex |].
  by case: (pselect (G x))=> hg; [left; split=> //; split | right; left].
have choose : exists y, (E `&` Y `&` G) y.
  apply: contrapT=> empty.
  have emptyE : E `&` Y `&` G = set0.
    by apply/seteqP; split=> x hx; [exfalso; apply: empty; exists x |].
  have h := @measure_binary_cover R X L hL _ _ _ contained.
  have hrest := measure_union_le (Y `\` G) (base `\` Y) hL.
  rewrite null add0e in hrest.
  rewrite emptyE (measure_empty hL) add0e in h.
  by move: (lt_le_trans volume_larger (le_trans h hrest)); rewrite ltxx.
have [y [[Ey Yy] Gy]] := choose.
exists y; split=> //; split=> //.
pose c := (z+t*:(a-z) : X).
have zE := @menne_shifted_ball_contains_x R n.+1 z a r z_base t t0.
have y_dist : mdist c y <= s by rewrite -tr; exact: Ey.
have z_dist : mdist z c <= s by rewrite metric_sym -tr; exact: zE.
have near := le_trans (metric_triangle z c y) (lerD z_dist y_dist).
split; apply: le_trans near _; nra.
Qed.

End EssentialHeight.
