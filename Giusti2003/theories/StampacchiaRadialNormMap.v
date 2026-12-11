(** Giusti (2003), section 10.4, p. 370. The ball case of the
    bi-Lipschitz change of domain used with the Stampacchia theorem.
    A radial map between the balls of two comparable norms preserves
    the radius measured in the respective norms. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import RealNormUP.

Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section RadialMap.
Variables (R : realType) (V : lmodType R).
Implicit Types N P : V -> R.

Definition giusti_10_63_radial_norm_map N P (x : V) := (N x/P x)*:x.

Local Lemma radial_norm_ratio_cancel N P : is_real_norm N -> is_real_norm P ->
  forall x, (N x/P x)*P x = N x.
Proof.
move=> [hN _] [hP hP0] x.
case: (eqVneq (P x) 0)=> [e|hne]; last by rewrite divfK.
by move: (hP0 _ e)=> ->; rewrite (real_seminorm_zero hN) !mul0r.
Qed.

Lemma giusti_10_63_radial_norm_map_radius N P : is_real_norm N -> is_real_norm P ->
  forall x, P (giusti_10_63_radial_norm_map N P x) = N x.
Proof.
move=> hN hP x.
have hRatio := divr_ge0 (real_seminorm_nonnegative hN.1 x) (real_seminorm_nonnegative hP.1 x).
rewrite /giusti_10_63_radial_norm_map (real_seminorm_scale hP.1) (ger0_norm hRatio).
exact: (@radial_norm_ratio_cancel N P hN hP x).
Qed.

Lemma giusti_10_63_radial_norm_map_inverse N P : is_real_norm N -> is_real_norm P ->
  cancel (giusti_10_63_radial_norm_map N P) (giusti_10_63_radial_norm_map P N).
Proof.
move=> hN hP x.
case: (eqVneq x 0)=> [->|hx]; first by rewrite /giusti_10_63_radial_norm_map !scaler0.
pose c := N x/P x.
have hn : 0 < N x by rewrite (real_norm_positive hN.1 hN.2).
have hp : 0 < P x by rewrite (real_norm_positive hP.1 hP.2).
have hc : 0 < c := divr_gt0 hn hp.
rewrite /giusti_10_63_radial_norm_map -/c.
have eP : P (c*:x) = N x := giusti_10_63_radial_norm_map_radius hN hP x.
rewrite eP (real_seminorm_scale hN.1) (ger0_norm (ltW hc)) scalerA.
have e : N x/(c*N x)*c = 1.
  have hn0 : N x != 0 by rewrite gt_eqF.
  have hc0 : c != 0 by rewrite gt_eqF.
  have eInverse : (c*N x)^-1 = (N x)^-1*c^-1.
    by rewrite invfM mulrC.
  rewrite eInverse.
  have e0 : N x*((N x)^-1*c^-1)*c = (N x/N x)*(c^-1*c) by ring.
  by rewrite e0 divff // mulVf // mulr1.
by rewrite e scale1r.
Qed.

Local Lemma seminorm_reverse_triangle N : is_real_seminorm N ->
  forall x y, Num.norm (N x-N y) <= N (x-y).
Proof.
move=> hN x y.
have hx := real_seminorm_triangle hN (x-y) y.
have hy := real_seminorm_triangle hN (y-x) x.
rewrite subrK in hx.
rewrite subrK in hy.
rewrite (real_seminorm_subtract hN y x) in hy.
apply/ler_normlP; split.
- by rewrite opprB lerBlDr.
by rewrite lerBlDr.
Qed.

Theorem giusti_10_63_radial_norm_map_lipschitz N P L :
  is_real_norm N -> is_real_norm P -> 0 <= L ->
  (forall x, N x <= L*P x) ->
  forall x y, P (giusti_10_63_radial_norm_map N P x -
    giusti_10_63_radial_norm_map N P y) <= (3*L)*P (x-y).
Proof.
move=> hN hP hL hBound x y.
pose ratio x := N x/P x.
have hNonneg z : 0 <= ratio z :=
  divr_ge0 (real_seminorm_nonnegative hN.1 z) (real_seminorm_nonnegative hP.1 z).
have hRatio z : ratio z <= L.
  rewrite /ratio.
  case: (eqVneq z 0)=> [->|hz].
  - by rewrite (real_seminorm_zero hN.1) mul0r.
  have hz0 : 0 < P z by rewrite (real_norm_positive hP.1 hP.2).
  by rewrite (ler_pdivrMr _ _ hz0); exact: hBound.
change (P (ratio x*:x-ratio y*:y) <= (3*L)*P (x-y)).
have eVector : ratio x*:x-ratio y*:y = ratio y*:(x-y)+(ratio x-ratio y)*:x.
  by rewrite scalerBr scalerBl [RHS]addrC addrA subrK.
rewrite eVector.
apply: le_trans (real_seminorm_triangle hP.1 _ _) _.
rewrite !(real_seminorm_scale hP.1) (ger0_norm (hNonneg y)).
have h1 := ler_wpM2r (real_seminorm_nonnegative hP.1 (x-y)) (hRatio y).
have h2 : Num.norm (ratio x-ratio y)*P x <= (2*L)*P (x-y).
  rewrite -(ger0_norm (real_seminorm_nonnegative hP.1 x)) -normrM mulrBl.
  rewrite /ratio (radial_norm_ratio_cancel hN hP x).
  have e : N x-ratio y*P x = (N x-N y)+ratio y*(P y-P x).
    rewrite mulrBr /ratio (radial_norm_ratio_cancel hN hP y).
    by rewrite addrA subrK.
  rewrite -/ratio e; apply: le_trans (ler_normD _ _) _.
  rewrite normrM (ger0_norm (hNonneg y)).
  have hN0 := le_trans (seminorm_reverse_triangle hN.1 x y) (hBound (x-y)).
  have hP0 := seminorm_reverse_triangle hP.1 y x.
  rewrite (real_seminorm_subtract hP.1 y x) in hP0.
  have hP1 := le_trans (ler_wpM2l (hNonneg y) hP0) h1.
  have eL : 2*L = L+L by ring.
  rewrite eL mulrDl.
  exact: lerD hN0 hP1.
have eL : 3*L = L+2*L by ring.
rewrite eL mulrDl.
exact: lerD h1 h2.
Qed.
End RadialMap.
