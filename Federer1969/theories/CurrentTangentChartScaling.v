(** Federer (1969), 4.3.16, pp. 456–457. A differentiable
    chart rescaled at its base point converges uniformly on
    each compact set to its actual differential. The original
    quantitative Lipschitz bounds are preserved. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals lra.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormDifferentialUP InnerNorm HilbertFormCompactness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentChartScaling.
Variable R : realType.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R p).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R p)).
Variables (f : X -> Y) (b : X).

(** Source for [current_tangent_chart_rescale]: the rescaled chart
    g_j(x) = r_j[f(b+x/r_j)−f(b)] on p. 456. *)
Definition current_tangent_chart_rescale (r : R) (x : X) : Y :=
  r *: (f (b + r^-1 *: x) - f b).

(** Source for [current_tangent_chart_difference_norm]: the exact
    comparison of distances of 4.3.16, p. 456. *)
Lemma current_tangent_chart_difference_norm r x y :
  0 < r ->
  NY (current_tangent_chart_rescale r x - current_tangent_chart_rescale r y) =
  r * NY (f (b + r^-1 *: x) - f (b + r^-1 *: y)).
Proof.
move=> hr; rewrite /current_tangent_chart_rescale -scalerBr.
by rewrite opprB addrA subrK inner_normZ (ger0_norm (ltW hr)).
Qed.

(** Source for [current_tangent_chart_rescale_bounds]: a common upper
    and lower Lipschitz estimate is preserved by rescaling, as used
    on p. 457 to control compact inverse images. *)
Lemma current_tangent_chart_rescale_bounds a c r :
  0 < r ->
  (forall x y, a * NX (x - y) <= NY (f x - f y) <= c * NX (x - y)) ->
  forall x y,
  a * NX (x - y) <=
    NY (current_tangent_chart_rescale r x - current_tangent_chart_rescale r y)
    <= c * NX (x - y).
Proof.
move=> hr hLip x y.
have hInv : 0 < r^-1 by rewrite invr_gt0.
have e : (b + r^-1 *: x) - (b + r^-1 *: y) = r^-1 *: (x - y).
  by rewrite opprD addrACA subrr add0r scalerBr.
have /andP [hQ hQ'] := hLip (b + r^-1 *: x) (b + r^-1 *: y).
rewrite e inner_normZ (ger0_norm (ltW hInv)) in hQ hQ'.
have hL := ler_wpM2l (ltW hr) hQ.
have hU := ler_wpM2l (ltW hr) hQ'.
have hScale k z : r * (k * (r^-1 * z)) = k * z.
  rewrite mulrCA [r * (r^-1 * z)]mulrA mulfV ?mul1r //.
  exact: lt0r_neq0 hr.
rewrite current_tangent_chart_difference_norm //.
by apply/andP; split; [move: hL|move: hU]; rewrite hScale.
Qed.

(** Source for [current_tangent_chart_rescale_uniform]: the
    rescaled charts converge uniformly to the differential on
    bounded source sets, Federer 4.3.16, p. 457. *)
Lemma current_tangent_chart_rescale_uniform (D : Hom X Y) (M eps : R) :
  has_norm_differential NX NY setT f b D -> 0 <= M -> 0 < eps ->
  exists L : R, 0 < L /\ forall r, L <= r -> forall x, NX x <= M ->
    NY (current_tangent_chart_rescale r x - D x) <= eps.
Proof.
move=> hD hM hE.
pose c := eps / (M + 1).
have hM1 : 0 < M + 1 by lra.
have hc : 0 < c := divr_gt0 hE hM1.
have [d [hd hRem]] := norm_differential_remainder hD hc.
pose L := M / d + 1.
have hL : 0 < L.
  have hMD := divr_ge0 hM (ltW hd).
  rewrite /L; lra.
exists L; split; first exact hL.
move=> r hR x hX.
have hr := lt_le_trans hL hR.
have hi : 0 < r^-1 by rewrite invr_gt0.
have hS : NX (r^-1 *: x) < d.
  rewrite inner_normZ (ger0_norm (ltW hi)) mulrC
    (ltr_pdivrMr _ _ hr).
  apply: le_lt_trans hX _.
  have hL' : M / d < L by rewrite /L -{1}[M / d]addr0 ltrD2l ltr01.
  have hMrd := lt_le_trans hL' hR.
  by move: hMrd; rewrite (ltr_pdivrMr _ _ hd) mulrC.
have hE0 := hRem (r^-1 *: x) Logic.I hS.
rewrite inner_normZ (ger0_norm (ltW hi)) in hE0.
have e : current_tangent_chart_rescale r x - D x =
    r *: (f (b + r^-1 *: x) - f b - D (r^-1 *: x)).
  by rewrite /current_tangent_chart_rescale [RHS]scalerBr
    (linZ (hom_linear D))
    scalerA mulfV ?(lt0r_neq0 hr) ?scale1r.
rewrite e inner_normZ (ger0_norm (ltW hr)).
apply: le_trans (ler_wpM2l (ltW hr) hE0) _.
rewrite mulrCA [r * (r^-1 * NX x)]mulrA mulfV ?(lt0r_neq0 hr) ?mul1r //.
apply: le_trans (ler_wpM2l (ltW hc) hX) _.
rewrite /c mulrAC (ler_pdivrMr _ _ hM1).
nra.
Qed.

(** Source for [current_tangent_chart_differential_lower]: a
    lower Lipschitz bound survives the actual linear blow-up
    at the chart point in Federer 4.3.17(1), p. 457. *)
Lemma current_tangent_chart_differential_lower (D : Hom X Y) a c :
  has_norm_differential NX NY setT f b D ->
  (forall x y, a * NX (x - y) <= NY (f x - f y) <= c * NX (x - y)) ->
  forall x, a * NX x <= NY (D x).
Proof.
move=> hD hB x; rewrite leNgt; apply/negP=> hBad.
pose eps := (a * NX x - NY (D x))/2.
have he : 0 < eps by rewrite /eps divr_gt0 ?ltr0n ?subr_gt0.
have [r [hr hR]] := current_tangent_chart_rescale_uniform hD
  (inner_norm_nonnegative (@euclidean_inner_productP R n) x) he.
have hErr := hR r (lexx _) x (lexx _).
have hLow := (andP (current_tangent_chart_rescale_bounds hr hB x 0)).1.
have hZero : current_tangent_chart_rescale r 0 = 0.
  by rewrite /current_tangent_chart_rescale scaler0 addr0 subrr scaler0.
rewrite !subr0 hZero subr0 in hLow.
have hTriangle := real_seminorm_triangle
  (inner_norm_real_norm (@euclidean_inner_productP R p)).1
  (current_tangent_chart_rescale r x - D x) (D x).
rewrite subrK in hTriangle.
move: (le_trans hLow hTriangle); rewrite /eps in hErr.
lra.
Qed.
End CurrentTangentChartScaling.
