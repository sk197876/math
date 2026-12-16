(** Simon (1997), Section 4, p. 399. The number of balls in the
    covering argument is uniform under translation and dilation.
    This module treats the Euclidean weights used by Menne. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanNormClosedBalls HilbertFormCompactness
  CompactFiniteCover MetricClosedBalls SubmanifoldCompactChartExistence RealNormUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanCover.
Variables (R : realType) (n : nat).
Local Notation hN := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hN).
Local Notation X := (inner_metric_space hN).
Local Notation B a r := [set x : X | N (x-a) < r].

(** Source for [simon_4_uniform_ball_cover]: the finite covers used in
    the first paragraph of the proof and before equation (1) on p. 399.
    Cover the normalised inner ball once and transport its centres. *)
Theorem simon_4_uniform_ball_cover (alpha beta : R) :
  0 < alpha < 1 -> 0 < beta ->
  exists I : finType, forall (a : X) (r : R), 0 < r ->
    exists centres : I -> X,
      (forall i, B (centres i) ((1-alpha)*r) `<=` B a r) /\
      B a (alpha*r) `<=` \bigcup_i B (centres i) (beta*r).
Proof.
move=> /andP [ha0 ha1] hb.
pose K := [set x : X | N (x-0) <= alpha].
have hK : compact K.
  have hEq : K = metric_closed_ball (0:X) alpha.
    by apply/seteqP; split=> x; rewrite /K /metric_closed_ball /= inner_metric_distanceE
      sub0r inner_normN subr0.
  rewrite hEq; exact: euclidean_inner_closed_ball_compact.
have hOpen x : open (B x beta).
  have e : B x beta = [set y : X | mdist x y < beta].
    by apply/seteqP; split=> z /=; rewrite inner_metric_distanceE -opprB inner_normN.
  by rewrite e; exact: metric_open_ball_open.
have hFull : K `<=` \bigcup_(x in K) B x beta.
  move=> x hx; exists x=> //; rewrite /= subrr inner_norm0.
  exact hb.
have [F hFK hCover] := @compact_open_finite_cover X X K (fun x=>B x beta) K hK
  (fun x _=> hOpen x) hFull.
pose J := [the finType of (fset_sub_type F)].
exists J.
move=> a r hr.
pose centre (i : F) : X := a + r*:val i.
have hCentre i : N (centre i-a) <= alpha*r.
  rewrite /centre addrAC subrr add0r inner_normZ (ger0_norm (ltW hr)) [alpha*r]mulrC.
  have hi : K (val i) := set_mem (hFK (val i) (valP i)).
  change (is_true (N (val i-0) <= alpha)) in hi.
  rewrite subr0 in hi.
  exact: (@ler_wpM2l R r (ltW hr) _ _ hi).
exists centre; split.
- move=> i x hx.
  have hTriangle := real_seminorm_triangle (inner_norm_real_norm hN).1
    (x-centre i) (centre i-a).
  have e : x-centre i+(centre i-a) = x-a by rewrite addrA subrK.
  rewrite e in hTriangle.
  change (N (x-a) < r).
  have hSum : N (x-centre i)+N (centre i-a) < (1-alpha)*r+alpha*r.
    exact: ltr_leD hx (hCentre i).
  have hRadius : (1-alpha)*r+alpha*r=r by rewrite -mulrDl subrK mul1r.
  rewrite hRadius in hSum.
  exact: le_lt_trans hTriangle hSum.
move=> y hy.
pose z : X := r^-1 *: (y-a).
have hZ : K z.
  rewrite /K /= subr0 /z inner_normZ normfV (ger0_norm (ltW hr)).
  rewrite mulrC ler_pdivrMr //.
  exact: ltW hy.
have [i hi hNear] := hCover z hZ.
exists ([` hi]%fset) => //.
change (N (y-centre ([` hi]%fset)) < beta*r).
have hz : a+r*:z=y.
  rewrite /z scalerA mulfV ?gt_eqF // scale1r.
  by rewrite addrC subrK.
have hDiff : y-centre ([` hi]%fset) = r*:(z-i).
  rewrite /centre /= -[y]hz scalerBr opprD addrACA subrr add0r.
  by [].
rewrite hDiff inner_normZ (ger0_norm (ltW hr)) [beta*r]mulrC ltr_pM2l //.
Qed.
End EuclideanCover.
