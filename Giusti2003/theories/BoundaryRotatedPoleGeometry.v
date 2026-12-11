(** Giusti (2003), section 8.5 and Theorem 10.3. Each boundary
    point admits orthogonal coordinates placing its sufficiently
    small physical neighbourhood inside the pole patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit
  FiniteCoordinates OrthogonalMaps InnerMetric InnerNorm InnerNormedTopology
  LipschitzUP.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartLipschitz BallBoundaryHalfBall
  BoundaryFiniteBallCover.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryRotatedPoleGeometry.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation hX := (@euclidean_inner_productP R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation join := (@euclidean_join R n).
Local Notation head := (@coordinate_head R n).
Local Notation tail := (@coordinate_tail R n).
Local Notation pole := (join (0,r)).
Local Notation patch rho := [set x : E | 0 < head x /\ NX x < rho].

Theorem giusti_10_3_rotated_pole_neighbourhood p :
  NX p=r ->
  exists Q : {linear X -> X}, is_orthogonal_map dot dot Q /\ Q p = pole /\
    forall rho, 0 < rho -> rho < r/2 ->
      exists s, 0 < s /\ forall x : E, NX x < r -> NX (x-p) < s ->
        (chart @` patch rho) (Q x).
Proof.
move=> hp.
have [Q [hQ [hQP hLocal]]] := @giusti_10_3_ball_chart_at_boundary_point R n r hr p hp.
exists Q; split=> //; split=> //.
move=> rho hRho hR.
pose s := Order.min (r/24) (rho/6).
have hs : 0 < s by rewrite /s lt_min !divr_gt0 ?ltr0n.
have hsr : s <= r/24 by rewrite /s ge_min lexx.
have hsR : s <= rho/6 by rewrite /s ge_min lexx orbT.
have h24 : r/24 < r/12.
  have e : r/12 = r/24+r/24 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite e ltrDl divr_gt0 ?ltr0n.
have hZn : tail pole = (0:Y) := congr1 fst (@euclidean_joinK R n (0,r)).
have hPole : small pole by rewrite /giusti_8_5_ball_chart_smaller_strip /= hZn normr0 divr_gt0 ?ltr0n.
have ePole : chart pole = 0.
  rewrite giusti_8_5_ball_boundary_chart_join /giusti_8_5_spherical_graph normr0 expr0n // subr0.
  rewrite sqrtr_sqr (ger0_norm (ltW hr)) subrr /euclidean_join /= !linear0 addr0.
  exact: erefl.
exists s; split=> // x hx hdist.
have hXsmall := (hLocal x (lt_trans (lt_le_trans hdist hsr) h24)).1.
have hQnorm := @orthogonal_map_norm R X X dot dot hX hX Q hQ.
have eQ : Q x-pole = Q (x-p) by rewrite -hQP linearB.
have hLip := (@giusti_8_5_ball_chart_lipschitz R n r hr).2 (Q x) pole hXsmall hPole.
rewrite !inner_metric_distanceE ePole subr0 eQ hQnorm in hLip.
have hZ : NX (chart (Q x)) < rho.
  apply: le_lt_trans hLip _.
  have hSmall : NX (x-p) < rho/6 := lt_le_trans hdist hsR.
  have h3 : 3*NX (x-p) < 3*(rho/6) by rewrite ltr_pM2l ?ltr0n.
  have e3 : 3*(rho/6) = rho/2 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  rewrite e3 in h3; apply: lt_trans h3 _.
  by rewrite ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrDl.
pose z := chart (Q x).
have hIz : chart z = Q x := @giusti_8_5_ball_boundary_chart_involutive R n r (Q x).
have hZnorm : `|z:E| < r/2 by rewrite inner_norm_topologyE; exact: lt_trans hZ hR.
have hZB : `|chart z:E| < r.
  by rewrite hIz inner_norm_topologyE hQnorm.
have eZ := @euclidean_splitK R n z.
have hZ0 : `|join (tail z,head z):E| < r/2 by rewrite eZ.
have hEq := @giusti_8_5_ball_boundary_chart_half_ball R n r hr (tail z) (head z) hZ0.
rewrite eZ in hEq.
exists z; last exact: hIz.
by split; first by rewrite -hEq.
Qed.
End BoundaryRotatedPoleGeometry.
