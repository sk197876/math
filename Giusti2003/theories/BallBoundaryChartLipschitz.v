(** Giusti (2003), section 8.5, pp. 284–285. On a smaller strip the
    spherical graph is Lipschitz. The chart is Lipschitz there and
    preserves the strip, so its inverse has the same bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNormedTopology InnerNorm EuclideanCoordinateSplit EuclideanBallVolume
  FiniteCoordinates LipschitzUP Bilinear.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryLipschitz.
Variables (R : realType) (n : nat).
Local Notation E k := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation tail := (@coordinate_tail R n).
Local Notation head := (@coordinate_head R n).
Local Notation join := (@euclidean_join R n).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation g := (@giusti_8_5_spherical_graph R n r).
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).

Local Lemma half_radius_pos : 0 < r/2.
Proof. by rewrite divr_gt0 ?ltr0n. Qed.

Local Lemma half_radius_lt : r/2 < r.
Proof. by rewrite ltr_pdivrMr ?ltr0n // mulrDr !mulr1 ltrDl. Qed.

Lemma giusti_8_5_spherical_graph_half_radius_lower (z : E n) :
  `|z| < r/2 -> r/2 < g z.
Proof.
move=> hz.
have r2 : 2*(r/2) = r by rewrite mulrC divfK ?pnatr_eq0.
have hzr := lt_trans hz half_radius_lt.
have hg := @giusti_8_5_spherical_graph_positive R n r hr z hzr.
rewrite -(@ltr_pXn2r _ 2) ?nnegrE ?(ltW half_radius_pos) ?(ltW hg) //.
rewrite (@giusti_8_5_spherical_graph_square R n r hr z hzr).
have e : r^+2-(r/2)^+2 = (r/2)^+2+2*(r/2)^+2 by rewrite -{1}r2; ring.
apply: le_lt_trans (_ : (r/2)^+2 <= r^+2-(r/2)^+2) _.
  by rewrite e lerDl mulr_ge0 ?ler0n ?sqr_ge0.
by rewrite ltrD2l ltrN2 (@ltr_pXn2r _ 2) ?nnegrE ?normr_ge0 ?(ltW half_radius_pos).
Qed.

Theorem giusti_8_5_spherical_graph_lipschitz (z w : E n) :
  `|z| < r/2 -> `|w| < r/2 -> `|g z-g w| <= `|z-w|.
Proof.
move=> hz hw.
have hzR := lt_trans hz half_radius_lt.
have hwR := lt_trans hw half_radius_lt.
have hgZ := giusti_8_5_spherical_graph_half_radius_lower hz.
have hgW := giusti_8_5_spherical_graph_half_radius_lower hw.
have hSum : 0 < g z+g w := addr_gt0 (lt_trans half_radius_pos hgZ) (lt_trans half_radius_pos hgW).
have hComp : `|z| + `|w| <= g z+g w := lerD (ltW (lt_trans hz hgZ)) (ltW (lt_trans hw hgW)).
have e1 : (g z-g w)*(g z+g w) = (g z)^+2-(g w)^+2 by ring.
have e2 : (g z)^+2-(g w)^+2 = -((`|z| - `|w|)*(`|z| + `|w|)).
  rewrite !(@giusti_8_5_spherical_graph_square R n r hr) //.
  ring.
have e := congr1 (fun t : R => `|t|) (eq_trans e1 e2).
rewrite normrN !normrM (ger0_norm (ltW hSum))
  (ger0_norm (addr_ge0 (normr_ge0 z) (normr_ge0 w))) in e.
rewrite -(ler_pM2r hSum) e.
apply: le_trans (@ler_wpM2l R _ (normr_ge0 _) _ _ hComp) _.
exact: (@ler_wpM2r R _ (ltW hSum) _ _ (ler_dist_dist z w)).
Qed.

Definition giusti_8_5_ball_chart_smaller_strip : set (E n.+1) := [set x | `|(tail x : E n)| < r/2].
Local Notation small := giusti_8_5_ball_chart_smaller_strip.

Theorem giusti_8_5_ball_chart_lipschitz : is_metric_lipschitz_bound small chart 3.
Proof.
split; first exact: ler0n.
move=> x y hx hy.
rewrite !inner_metric_distanceE -!inner_norm_topologyE.
have hDst (z : E n.+1) : `|z| ^+2 = `|(tail z : E n)| ^+2+(head z)^+2.
  have he : join (tail z,head z) = z := @euclidean_splitK R n z.
  by move: (@euclidean_join_norm R n (tail z) (head z)); rewrite he.
have hTail (z : E n.+1) : `|(tail z : E n)| <= `|z|.
  by rewrite -(@ler_pXn2r _ 2) ?nnegrE ?normr_ge0 // hDst lerDl sqr_ge0.
have hHead (z : E n.+1) : `|head z| <= `|z|.
  by rewrite -(@ler_pXn2r _ 2) ?nnegrE ?normr_ge0 // hDst -normrX
    (ger0_norm (sqr_ge0 (head z))) lerDr sqr_ge0.
pose z := (chart x-chart y : E n.+1).
have eT : tail z = tail (x-y).
  rewrite /z !(linB (@coordinate_tail_linear R n)).
  by rewrite !giusti_8_5_ball_boundary_chart_tail.
have eH w : head (chart w) = g (tail w)-head w.
  have h := @euclidean_joinK R n (tail w,g (tail w)-head w).
  exact: (congr1 snd h).
have hb : `|head z| <= 2*`|x-y|.
  have eB : head z = (g (tail x)-g (tail y))-head (x-y).
    rewrite /z !(linB (@coordinate_head_linear R n)) !eH.
    ring.
  rewrite eB; apply: le_trans (ler_normB _ _) _.
  have hG := @giusti_8_5_spherical_graph_lipschitz (tail x) (tail y) hx hy.
  rewrite -(linB (@coordinate_tail_linear R n)) in hG.
  have -> : 2*`|x-y| = `|x-y| + `|x-y| by ring.
  exact: lerD (le_trans hG (hTail (x-y))) (hHead (x-y)).
have hChart (z0 : E n.+1) : `|z0| <= `|(tail z0 : E n)| + `|head z0|.
  rewrite -(@ler_pXn2r _ 2) ?nnegrE ?normr_ge0 ?addr_ge0 // hDst.
  have eN : (head z0)^+2 = `|head z0| ^+2.
    by rewrite -normrX (ger0_norm (sqr_ge0 (head z0))).
  rewrite eN.
  set a := `|(tail z0 : E n)|; set b := `|head z0|.
  have eB : (a+b)^+2 = a^+2+b^+2+2*a*b by ring.
  by rewrite eB lerDl !mulr_ge0 ?ler0n ?normr_ge0.
apply: le_trans (hChart z) _.
rewrite eT; apply: le_trans (lerD (hTail (x-y)) hb) _.
have -> : 3*`|x-y| = `|x-y| + 2*`|x-y| by ring.
exact: lexx.
Qed.
End BoundaryLipschitz.
