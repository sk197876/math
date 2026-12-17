(** Federer (1969), 4.3.10, pp. 447–448: perturbations of the
    midpoint ball used when passing to the integral-flat limits
    of 4.3.11, p. 448. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerNormDifferential
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralHolderGeometry.
Variable R : realType.
Variable n : nat.
Local Notation Y := (R_n R n).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation B y r := (@metric_closed_ball R [the metricType R of YT] y r).
Local Notation mid a b := ((2:R)^-1 *: (a+b)).
Local Notation radius a b := (NY (a-b)/2).

(** Source for [slice_integral_holder_midpoint_perturbation]: the
    compact-containment condition in 4.3.10, pp. 447–448, persists
    under small changes of both endpoints. *)
Lemma slice_integral_holder_midpoint_perturbation (a b a' b' : YT) r :
  0 < r -> mdist a a' < r -> mdist b b' < r ->
  B (mid a' b') (radius a' b') `<=` B (mid a b) (radius a b+r+r) /\
  `|NY (a-b)-NY (a'-b')| <= r+r.
Proof.
move=> hr ha hb.
rewrite !real_norm_metric_distanceE in ha hb.
have hSum : NY ((a-a')+(b-b')) <= r+r := le_trans
  (real_seminorm_triangle hNY.1 _ _) (lerD (ltW ha) (ltW hb)).
have hAB : (a-b)-(a'-b') = (a-a')-(b-b').
  by rewrite !opprB [b'-a']addrC addrACA [-b+b']addrC.
have hErr : `|NY (a-b)-NY (a'-b')| <= r+r.
  apply: le_trans (@inner_norm_reverse_triangle R Y _ (@euclidean_inner_productP R n) _ _) _.
  rewrite hAB.
  have h := real_seminorm_triangle hNY.1 (a-a') (-(b-b')).
  rewrite (real_seminorm_negate hNY.1) in h.
  exact: le_trans h (lerD (ltW ha) (ltW hb)).
split=> //.
have hHalf : (r+r)/2 = r by rewrite mulrDl -splitr.
have hC : mdist (mid a b) (mid a' b') <= r.
  rewrite real_norm_metric_distanceE -scalerBr opprD addrACA
    (real_seminorm_scale hNY.1) ger0_norm ?invr_ge0 ?ler0n //.
  apply: le_trans (ler_wpM2l _ hSum) _; first by rewrite invr_ge0 ler0n.
  by rewrite mulrC hHalf.
have hRad : radius a' b' <= radius a b+r.
  have hn := hErr; rewrite distrC in hn.
  have h1 := le_trans (ler_norm (NY (a'-b')-NY (a-b))) hn.
  have h2 : NY (a'-b') <= NY (a-b)+(r+r).
    have h := lerD h1 (lexx (NY (a-b))).
    by rewrite subrK [r+r+NY (a-b)]addrC in h.
  have hInv : 0 <= (2:R)^-1 by rewrite invr_ge0 ler0n.
  have h2r := ler_wpM2r hInv h2.
  by rewrite mulrDl hHalf in h2r.
move=> x hx.
change (is_true (mdist (mid a b) x <= radius a b+r+r)).
apply: le_trans (metric_triangle (mid a b) (mid a' b') x) _.
rewrite [radius a b+r+r]addrC.
exact: lerD hC (le_trans hx hRad).
Qed.

End SliceIntegralHolderGeometry.
