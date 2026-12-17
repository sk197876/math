(** Federer (1969), 4.3.16, pp. 456–457. The lower radial
    bound persists in the derivative. It keeps all the
    rescaled preimages of a fixed target ball in one source ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLocal InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentProperDifferential.
Variable R : realType.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R p).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R p)).
Variable (f : X -> Y) (b : X) (D : Hom X Y) (alpha beta : R).
Hypothesis hDiff : has_norm_differential NX NY setT f b D.
Hypotheses (hAlpha : 0 < alpha) (hBeta : 0 < beta).
Hypothesis hBelow : forall x, NY (f x-f b) <= beta -> alpha*NX (x-b) <= NY (f x-f b).

(** Source for [current_tangent_derivative_radial_bound]: the
    derivative in Federer 4.3.16, pp. 456–457, inherits the
    same lower bound from the rescaled maps by differentiability. *)
Lemma current_tangent_derivative_radial_bound v : alpha * NX v <= NY (D v).
Proof.
case: (eqVneq v 0)=> [->|hv].
  change (alpha * NX 0 <= NY (hom_as_linear D 0)).
  by rewrite linear0 (real_seminorm_zero hNX.1) mulr0 (real_seminorm_zero hNY.1).
have hV : 0 < NX v by rewrite (real_norm_positive hNX.1 hNX.2 v).
apply/negPn/negP=> hBad.
have hLess : NY (D v) < alpha*NX v by rewrite ltNge.
pose eps := (alpha*NX v-NY (D v))/(2*NX v).
have he : 0 < eps by rewrite /eps divr_gt0 ?subr_gt0 ?mulr_gt0 ?ltr0n.
have [c [hc [r [hr hInc]]]] := norm_differential_increment_bound hNY hDiff.
have [s [hs hRem]] := norm_differential_remainder hDiff he.
pose a := Num.min r (Num.min s (beta/c)).
have ha : 0 < a by rewrite /a !lt_min hr hs divr_gt0.
pose t := a/(2*NX v).
have ht : 0 < t by rewrite /t divr_gt0 ?mulr_gt0 ?ltr0n.
pose w := t*:v.
have hW : NX w = a/2.
  rewrite /w (real_seminorm_scale hNX.1) (gtr0_norm ht) /t invfM.
  by rewrite -!mulrA mulVf ?gt_eqF // mulr1.
have ha2 : NX w < a.
  rewrite hW ltr_pdivrMr ?ltr0n //.
  by rewrite ltr_pMr ?ltr1n.
have har : a <= r by rewrite /a ge_min lexx.
have has : a <= s by rewrite /a !ge_min lexx orbT.
have hab : a <= beta/c by rewrite /a !ge_min lexx !orbT.
have hWr : NX w < r := lt_le_trans ha2 har.
have hWs : NX w < s := lt_le_trans ha2 has.
have hWc : NX w <= beta/c := le_trans (ltW ha2) hab.
have hF := hInc w Logic.I hWr.
have hFB : NY (f (b+w)-f b) <= beta.
  apply: le_trans hF _.
  have h := ler_wpM2l (ltW hc) hWc.
  by rewrite [c*(beta/c)]mulrC divfK ?gt_eqF in h.
have hLower := @hBelow (b+w) hFB.
have eW : b+w-b = w by rewrite [b+w]addrC addrK.
rewrite eW in hLower.
have hUpper := hRem w Logic.I hWs.
have hTri := real_seminorm_triangle hNY.1 (f (b+w)-f b-D w) (D w).
rewrite subrK in hTri.
have hComb := le_trans hLower (le_trans hTri (lerD hUpper (lexx _))).
have hDZ : D w = t*:D v.
  change (hom_as_linear D (t*:v) = t*:hom_as_linear D v).
  by rewrite linearZ.
have hNx : NX w = t*NX v by rewrite /w (real_seminorm_scale hNX.1) (gtr0_norm ht).
have hDy : NY (D w) = t*NY (D v) by rewrite hDZ (real_seminorm_scale hNY.1) (gtr0_norm ht).
rewrite hNx hDy in hComb.
rewrite (mulrCA alpha t) (mulrCA eps t) -mulrDr (ler_pM2l ht) in hComb.
have heValue : eps*NX v = (alpha*NX v-NY (D v))/2.
  rewrite /eps invfM -!mulrA mulVf ?gt_eqF // mulr1.
  by [].
rewrite heValue in hComb.
have hPositive : 0 < alpha*NX v-NY (D v) by rewrite subr_gt0.
have hHalf : (alpha*NX v-NY (D v))/2 < alpha*NX v-NY (D v).
  by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
by rewrite ltrBrDl addrC (le_gtF hComb) in hHalf.
Qed.

(** Source for [current_tangent_rescaled_radial_bound]: the
    preimage inequality for g_r in Federer 4.3.16, p. 457. *)
Lemma current_tangent_rescaled_radial_bound r (hr : 0 < r) x :
  NY (r*: (f (b+r^-1*:x)-f b)) <= r*beta ->
  alpha*NX x <= NY (r*: (f (b+r^-1*:x)-f b)).
Proof.
rewrite (real_seminorm_scale hNY.1) (gtr0_norm hr) (ler_pM2l hr)=> hx.
have h := @hBelow (b+r^-1*:x) hx.
have eW : b+r^-1*:x-b = r^-1*:x by rewrite [b+_]addrC addrK.
have hrI : 0 <= r^-1 by rewrite invr_ge0; exact: ltW hr.
rewrite eW (real_seminorm_scale hNX.1) (ger0_norm hrI) in h.
have hh := ler_wpM2l (ltW hr) h.
by rewrite (mulrCA r alpha) [r*(r^-1*NX x)]mulrA mulfV ?gt_eqF ?mul1r in hh.
Qed.
End CurrentTangentProperDifferential.
