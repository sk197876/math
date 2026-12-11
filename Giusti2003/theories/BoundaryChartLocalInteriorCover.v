(** Giusti (2003), section 8.5 and Theorem 10.3. Each point of
    the physical chart patch has an open neighbourhood whose
    image admits one radius of interior mollification. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormInequalities InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology
  LipschitzUP.
From GT2001 Require Import LocalMollification.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartLipschitz.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartInteriorCover.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation E := (inner_metric_space hX).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Variables (U P : set T).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hP : forall x, P x -> norm_domain_interior NX P x)
  (hPS : P `<=` small) (hV : chart @` P `<=` U).

Definition giusti_10_3_chart_interior_neighbourhood (A : set T) :=
  open A /\ A `<=` P /\ exists s, 0 < s /\
    chart @` A `<=` @gt_7_3_interior_domain R m U s.

Theorem giusti_10_3_chart_interior_cover :
  (\bigcup_(A in giusti_10_3_chart_interior_neighbourhood) A) = P.
Proof.
apply/seteqP; split=> x.
- by move=> [A hA hX]; exact: hA.2.1 x hX.
move=> hx.
have hUx : U (chart x) by apply: hV; exists x.
have [a [ha hA]] := @hU (chart x) hUx.
have [b [hb hB]] := @hP x hx.
pose d := Order.min b (a/6).
have hd : 0 < d by rewrite /d lt_min hb divr_gt0 ?ltr0n.
have hdb : d <= b by rewrite /d ge_min lexx.
have hda : d <= a/6 by rewrite /d ge_min lexx orbT.
pose A : set T := [set y | NX (y-x) < d].
have hAO : open A.
  rewrite openE=> y hy.
  have hInt := @norm_open_ball_domain_interior R X NX GX x d y hy.
  exact: (@norm_domain_interior_neighbourhood R X NX GX A y).1 hInt.
have hAP : A `<=` P.
  move=> y hy.
  have e : y = x+(y-x) by rewrite addrC subrK.
  by rewrite e; apply: hB; exact: lt_le_trans hy hdb.
exists A; last by rewrite /A /= subrr inner_norm0.
split=> //; split=> //.
exists (a/4); split; first by rewrite divr_gt0 ?ltr0n.
move=> y [z hz <-].
have hLip := @giusti_8_5_ball_chart_lipschitz R n r hr.
have hDist := hLip.2 z x (@hPS z (@hAP z hz)) (@hPS x hx).
rewrite !inner_metric_distanceE in hDist.
have hD : NX (chart z-chart x) < a/2.
  have hT : NX (z-x) < a/6 := lt_le_trans hz hda.
  apply: le_lt_trans hDist _.
  have e : a/2 = 3*(a/6) by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite e ltr_pM2l ?ltr0n.
exists (a/2); split.
- have e : a/2 = a/4+a/4 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  by rewrite e ltrDl divr_gt0 ?ltr0n.
move=> u hu.
have hTri := @inner_norm_triangle R X _ hX (u-chart z) (chart z-chart x).
have e : u-chart x = (u-chart z)+(chart z-chart x) by rewrite addrA subrK.
have hClose : NX (u-chart x) < a.
  rewrite e; apply: le_lt_trans hTri _.
  have e' : a = a/2+a/2 by field; rewrite ?pnatr_eq0 //; apply/eqP; rewrite pnatr_eq0.
  rewrite e'; exact: ler_ltD hu hD.
have e' : chart x+(u-chart x)=u by rewrite addrC subrK.
by move: (hA (u-chart x) hClose); rewrite e'.
Qed.
End BoundaryChartInteriorCover.
