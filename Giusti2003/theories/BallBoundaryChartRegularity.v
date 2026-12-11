(** Giusti (2003), section 8.5, p. 284, and Theorem 10.3, p. 352.
    The spherical chart and its inverse are smooth on the open strip
    over the disc supporting the boundary graph. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNormedTopology InnerProductUP InnerNorm Hom RealNormUP NormDifferentialUP
  NormRegularity NormRegularityOperations HilbertFormCompactness ScalarNormalizationRegularity
  FiniteCoordinates EuclideanCoordinateSplit EuclideanBallVolume.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryGraphRegularity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallChartStrip.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n.+1)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NS := (fun x : R^o => `|x|).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n.+1)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation tl := (@coordinate_tail R n).
Local Notation hd := (@coordinate_head R n).
Local Notation tl_in := (@coordinate_tail_inclusion R n).
Local Notation hd_in := (@coordinate_head_inclusion R n).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation g := (@giusti_8_5_spherical_graph R n r).
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).

Definition giusti_8_5_ball_chart_strip : set X := [set x | NY (tl x) < r].
Local Notation U := giusti_8_5_ball_chart_strip.

Lemma giusti_8_5_ball_boundary_chart_tail x : tl (chart x) = tl x.
Proof.
have h := @euclidean_joinK R n (tl x, g (tl x)-hd x).
exact: (congr1 fst h).
Qed.

Lemma giusti_8_5_ball_boundary_chart_strip x : U x -> U (chart x).
Proof. by rewrite /U /= giusti_8_5_ball_boundary_chart_tail. Qed.

Theorem giusti_8_5_ball_boundary_chart_regular k :
  norm_class hNX hNX U chart k.
Proof.
pose T := @HomMap R X Y tl (introT (asboolP _) (@coordinate_tail_linear R n)).
pose H := @HomMap R X R^o hd (introT (asboolP _) (@coordinate_head_linear R n)).
pose IT := @HomMap R Y X tl_in (introT (asboolP _) (@coordinate_tail_inclusion_linear R n)).
pose IH := @HomMap R R^o X hd_in (introT (asboolP _) (@coordinate_head_inclusion_linear R n)).
have hSplit x : (NX x)^+2 = (NY (T x))^+2 + (NS (H x))^+2.
  have h := @euclidean_join_norm R n (T x) (H x).
  have e : @euclidean_join R n (T x,H x) = x := @euclidean_splitK R n x.
  rewrite e !inner_norm_topologyE in h.
  by rewrite -normrX (ger0_norm (sqr_ge0 (H x))).
have hT x : NY (T x) <= NX x.
  rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative // hSplit.
  by rewrite lerDl exprn_ge0.
have hH x : NS (H x) <= NX x.
  rewrite -(@ler_pXn2r _ 2) ?nnegrE ?normr_ge0 ?inner_norm_nonnegative // hSplit.
  rewrite lerDr; exact: sqr_ge0.
have hIT y : NX (IT y) <= NY y.
  have e : @euclidean_join R n (y,0) = IT y by rewrite /euclidean_join /= linear0 addr0.
  have h := @euclidean_join_norm R n y 0.
  rewrite e !inner_norm_topologyE expr0n // addr0 in h.
  by rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative // h.
have hIH t : NX (IH t) <= NS t.
  have e : @euclidean_join R n (0,t) = IH t by rewrite /euclidean_join /= linear0 add0r.
  have h := @euclidean_join_norm R n 0 t.
  rewrite e !inner_norm_topologyE inner_norm0 expr0n // add0r in h.
  have en : (NS t)^+2 = t^+2 by rewrite -normrX (ger0_norm (sqr_ge0 t)).
  by rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative ?normr_ge0 // h en.
have hOpen x : U x -> norm_domain_interior NX U x.
  change (NY (T x) < r -> norm_domain_interior NX U x).
  move=> hx; exists (r-NY (T x)); split; first by rewrite subr_gt0.
  move=> v hv; change (NY (T (x+v)) < r).
  rewrite linearD /=.
  apply: le_lt_trans (real_seminorm_triangle hNY.1 (T x) (T v)) _.
  apply: le_lt_trans (lerD (lexx _) (hT v)) _.
  by move: hv; rewrite ltrBrDl.
have hTB : norm_bounded_linear NX NY T.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite mul1r; exact: hT.
have hHB : norm_bounded_linear NX NS H.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite mul1r; exact: hH.
have hTC := @norm_class_linear R X Y NX NY hNX hNY U T k hOpen hTB.
have hHC := @norm_class_linear R X R^o NX NS hNX hNS U H k hOpen hHB.
have hAllY (x : Y) : True -> norm_domain_interior NY (fun _ => True) x.
  by move=> _; exists 1; split=> //; exact: ltr01.
have hAllS (x : R^o) : True -> norm_domain_interior NS (fun _ => True) x.
  by move=> _; exists 1; split=> //; exact: ltr01.
have hITB : norm_bounded_linear NY NX IT.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite mul1r; exact: hIT.
have hIHB : norm_bounded_linear NS NX IH.
  exists 1; split; first exact: ler01.
  by move=> x; rewrite mul1r; exact: hIH.
have hITC := @norm_class_linear R Y X NY NX hNY hNX (fun _ => True) IT k hAllY hITB.
have hIHC := @norm_class_linear R R^o X NS NX hNS hNX (fun _ => True) IH k hAllS hIHB.
have hG := @giusti_8_5_spherical_graph_regular R n r hr k.
have hGT := @norm_class_composition R X Y R^o NX NY NS hNX hNY hNS U
  (fun y => NY y < r) T g k hTC hG.
have hGTC := @norm_class_open_restriction R X R^o NX NS hNX hNS
  (fun x => U x /\ NY (T x) < r) U (fun x => g (T x)) k
  (fun x hx => conj hx hx) hOpen hGT.
have hD := @norm_class_subtract R X R^o NX NS hNX hNS U (fun x => g (T x)) H k hGTC hHC.
have hTl := @norm_class_composition R X Y X NX NY NX hNX hNY hNX
  U (fun _ => True) T IT k hTC hITC.
have hHd := @norm_class_composition R X R^o X NX NS NX hNX hNS hNX
  U (fun _ => True) (fun x => g (T x)-H x) IH k hD hIHC.
have hTlC := @norm_class_open_restriction R X X NX NX hNX hNX
  (fun x => U x /\ True) U (fun x => IT (T x)) k (fun x hx => conj hx I) hOpen hTl.
have hHdC := @norm_class_open_restriction R X X NX NX hNX hNX
  (fun x => U x /\ True) U (fun x => IH (g (T x)-H x)) k (fun x hx => conj hx I) hOpen hHd.
exact: (@norm_class_add R X X NX NX hNX hNX U _ _ k hTlC hHdC).
Qed.
End BallChartStrip.
