(** OpenAI (2026), Lemma 6.2. The volume and projected mass of the excluded set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxThreshold.
Variable R : realType.

(** Source for [aer_flux_dense_ratio]: blueprint eq:pk:bad-volume.
    Divide the bound for the mass of the cube by the
    density threshold. The density factor cancels. *)
Lemma aer_flux_dense_ratio (L d X J : R) (r : nat) :
    0 < L -> 0 < d -> J <= L^+2* d* X ->
    (L^+(r+2)* d)^-1* J <= (L^+r)^-1* X.
Proof.
move=> lp dp cap.
have pos := mulr_gt0 (exprn_gt0 (r+2) lp) dp.
rewrite mulrC ler_pdivrMr //.
apply: le_trans cap _.
have eqn : (L^+r)^-1* X*(L^+(r+2)* d) = L^+2* d* X.
  rewrite exprD; field; exact (lt0r_neq0 (exprn_gt0 r lp)).
by rewrite eqn.
Qed.

(** Source for [aer_flux_defect_ratio]: blueprint eq:pk:bad-mass.
    The mass defect has the same upper bound as the tilt
    on the whole cube. The smallness of d suffices for
    the additional bound by a negative power of L. *)
Lemma aer_flux_defect_ratio (L d X M : R) (r : nat) :
    0 < L -> 0 < X -> d <= (L^+(r+2))^-1 -> M <= L^+2* d* X ->
    M <= (L^+r)^-1* X.
Proof.
move=> lp xp small cap.
apply: le_trans cap _; apply: (ler_wpM2r (ltW xp)).
apply: le_trans (ler_wpM2l (sqr_ge0 L) small) _.
by rewrite exprD mulrC invfM -mulrA mulVf ?gt_eqF ?exprn_gt0 // mulr1.
Qed.

(** Source for [aer_flux_projected_mass]: blueprint eq:pk:bad-mass.
    Here X denotes the coordinate volume of the cube,
    H the volume of the excluded part and W the mass
    of its inverse image. The factor L over X bounds
    the Gaussian kernel. *)
Lemma aer_flux_projected_mass (L X H W M : R) (r : nat) :
    2 <= L -> 0 < X -> H <= (L^+(r+4))^-1* X ->
    M <= (L^+(r+4))^-1* X -> W <= L* H+M ->
    L/X* W <= (L^+r)^-1.
Proof.
move=> size xp small defect est.
have lp := lt_le_trans (ltr0n R 2) size.
pose a := (L^+(r+4))^-1* X.
have ap : 0 < a by rewrite /a mulr_gt0 // invr_gt0 exprn_gt0.
have l1 := le_trans (ler1n R 2) size.
have bound : W <= L^+3* a.
  have le : L+1 <= L^+3.
    have more := ler_weXn2l l1 (leqnSn 2).
    apply: le_trans _ more; rewrite expr2; nra.
  apply: le_trans (le_trans est (lerD (ler_wpM2l (ltW lp) small) defect)) _.
  by have := ler_wpM2r (ltW ap) le; rewrite mulrDl mul1r.
apply: le_trans (ler_wpM2l (ltW (divr_gt0 lp xp)) bound) _.
have eqn : L/X*(L^+3* a) = (L^+r)^-1.
  rewrite /a exprD; field.
  by rewrite ?gt_eqF ?exprn_gt0 // ?andbT.
by rewrite eqn.
Qed.
End FluxThreshold.
