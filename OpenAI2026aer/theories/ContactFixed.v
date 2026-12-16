(** OpenAI (2026), Lemma 4.1. A fixed point theorem for
    Lipschitzian maps into the closed Euclidean unit ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealNormUP NormMetric InnerNorm
  InnerNormInequalities HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct MetricClosedBalls CoveringFamilyUP
  CoveringFamilyLaws MetricBoundedClosureLaws LipschitzUP LipschitzBasic.
From OpenAI2026aer Require Import ContactImage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ContactFixed.
Variable R : realType.
Variable p : nat.
Local Notation n := p.+1.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).

Let cut (x : X) := Num.min 1 (Num.max (2 - N x) 0).

Local Lemma cut_bounds x : 0 <= cut x <= 1.
Proof. by rewrite /cut le_min ge_min lexx le_max lexx orbT ler01. Qed.

Local Lemma cut_change x y : cut x - cut y <= N (x-y).
Proof.
have hx := (andP (cut_bounds x)).2.
have hy := (andP (cut_bounds y)).1.
have nn := inner_norm_nonnegative hB (x-y).
case: (leP (cut x) (cut y))=> v; first by lra.
have cx : cut x <= 2 - N x.
  have hi : 0 < cut x by lra.
  rewrite /cut lt_min lt_max ltxx orbF in hi.
  by rewrite /cut max_l ?ge_min ?lexx ?orbT //; lra.
have cy : 2 - N y <= cut y.
  have hi : cut y < 1 by lra.
  rewrite /cut gt_min ltxx orFb in hi.
  by rewrite /cut min_r ?le_max ?lexx //; lra.
have tr := inner_norm_triangle hB (y-x) x.
rewrite subrK -[y-x]opprB inner_normN in tr.
by lra.
Qed.

Variable g : X -> X.
Hypothesis bound : forall x, N (g x) <= 1.
Variable L : R.
Hypothesis pos : 0 <= L.
Hypothesis lip : forall x y, N (g x - g y) <= L * N (x-y).
Let f (x : X) := x - cut x *: g x.

Local Lemma cut_lipschitz :
  @is_locally_metric_lipschitz R XT XT setT f.
Proof.
apply: metric_lipschitz_is_local; exists (1 + (L + 1)).
have lp : 0 < 1 + (L + 1) by have h := pos; lra.
split; first exact lp.
split; first exact: ltW lp.
move=> x y _ _; rewrite !real_norm_metric_distanceE.
have [h0 h1] := andP (cut_bounds x).
have hc : `|cut x - cut y| <= N (x-y).
  rewrite ler_norml; apply/andP; split; last exact: cut_change.
  have hy := cut_change y x.
  rewrite -[y-x]opprB inner_normN in hy; by lra.
have diff : f x - f y = x-y -
  (cut x *: (g x - g y) + (cut x - cut y) *: g y).
  by rewrite /f scalerBr scalerBl addrA subrK !opprD !opprK addrACA.
rewrite diff !mulrDl !mul1r.
apply: le_trans (inner_norm_triangle hB _ _) _.
rewrite inner_normN.
apply: lerD (lexx _) _.
apply: le_trans (inner_norm_triangle hB _ _) _.
rewrite !inner_normZ (ger0_norm h0).
have a := ler_pM h0 (inner_norm_nonnegative hB _) h1 (lip x y).
have b := ler_pM (normr_ge0 _) (inner_norm_nonnegative hB _) hc (bound y).
rewrite mul1r in a; rewrite mulr1 in b; exact: lerD a b.
Qed.

(** Source for [aer_contact_fixed]: blueprint br:thm:retraction
    and br:cor:simplex. The map x ↦ x − cut(x) g(x) fixes
    the exterior of the ball of radius two. Each zero lies in
    the closed unit ball where the cut-off is one. *)
Theorem aer_contact_fixed : exists x, g x = x.
Proof.
pose A := @metric_open_ball R XT 0 2.
have oa : open A := covering_open_ball_open _ _.
have ba : metric_set_bounded A.
  apply: metric_bounded_subset
    _ (@covering_closed_ball_bounded R XT 0 2 (ler0n R 2)).
  by move=> x hx; exact: ltW hx.
have fixed x : ~ A x -> f x = x.
  change (~ (@mdist R XT 0 x < 2) -> f x = x).
  rewrite real_norm_metric_distanceE.
  rewrite sub0r inner_normN => h.
  have le : 2 - N x <= 0 by rewrite subr_le0 leNgt; apply/negP.
  by rewrite /f /cut (max_r le) (min_r ler01) scale0r subr0.
have az : A 0 := covering_open_ball_center _ (ltr0n R 2).
have [x _ fx] := @aer_contact_image R p A oa f cut_lipschitz fixed ba 0 az.
have eq : x = cut x *: g x by apply/eqP; rewrite -subr_eq0; exact/eqP.
have [h0 h1] := andP (cut_bounds x).
have small : N x <= 1.
  have b := ler_pM h0 (inner_norm_nonnegative hB _) h1 (bound x).
  by rewrite eq inner_normZ (ger0_norm h0); rewrite mul1r in b.
have co : cut x = 1.
  rewrite /cut min_l // le_max; apply/orP; left; by lra.
by exists x; rewrite co scale1r in eq.
Qed.
End ContactFixed.
