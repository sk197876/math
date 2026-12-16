(** Kolasiński, Lemma 10.13(1). The small-radius values obtained
    from the order-one cylinders force the constant and linear terms
    of the limiting polynomial to vanish. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring lra.
From Federer Require Import Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormedCurveDerivativeUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicCentre.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R).
Hypotheses (hNX : is_real_norm NX) (hNY : is_real_norm NY).
Variables (P : X -> Y) (A : Hom X Y) (k : nat) (C : R).

Theorem mk2_10_13_comparison_dyadic_centre_vanishes :
  (0 < k)%N -> 0 <= C -> has_norm_differential NX NY setT P 0 A ->
  (forall e, 0 < e -> exists K d, 0 <= K /\ 0 < d /\
    forall x s, NX x <= 1/2 -> 0 < s < d -> NY (P (s *: x)) <= C*e*s+K*s^+k.+1) ->
  P 0 = 0 /\ A = 0.
Proof.
move=> k0 C0 differential along.
have P0 : P 0 = 0.
  case: (eqVneq (P 0) 0)=> // nonzero.
  have h0 : 0 < NY (P 0) by rewrite (real_norm_positive hNY.1 hNY.2).
  have [K [d [K0 [d0 bound]]]] := along 1 ltr01.
  pose a := Num.min d (Num.min 1 (NY (P 0)/(C+K+1))).
  have a0 : 0 < a by rewrite /a !lt_min d0 ltr01 divr_gt0 //; lra.
  pose s := a/2.
  have s0 : 0 < s by rewrite /s divr_gt0 ?ltr0n.
  have sd : s < a by rewrite /s; lra.
  have bounds : s < d /\ s < 1 /\ s < NY (P 0)/(C+K+1).
    by move: sd; rewrite /a !lt_min=> /andP[sd /andP[s1 sp]]; split.
  have [s_d [s_one s_limit]] := bounds.
  have in_ball : NX 0 <= 1/2 by rewrite (real_seminorm_zero hNX.1) divr_ge0 ?ler01 ?ler0n.
  have s_range : 0 < s < d by rewrite s0 s_d.
  have value := bound 0 s in_ball s_range.
  rewrite scaler0 mulr1 in value.
  have power : s^+k.+1 <= s.
    have h := @ler_wiXn2l R s (ltW s0) (ltW s_one) k.+1 1%N (ltn0Sn k).
    by rewrite expr1 in h.
  have upper := le_trans value (lerD (lexx _) (ler_wpM2l K0 power)).
  rewrite ltr_pdivlMr in s_limit; last by lra.
  exfalso; nra.
split; first exact P0.
have zero_on_half x : NX x <= 1/2 -> A x = 0.
  move=> small_x.
  have limit := @norm_differential_directional_limit R X Y NX NY hNX hNY setT P 0 A differential x.
  have simplify : (fun t => t^-1 *: (P (0+t *: x)-P 0)) = (fun t => t^-1 *: P (t *: x)).
    by apply: funext=> t; rewrite add0r P0 subr0.
  rewrite simplify in limit.
  have other : punctured_norm_limit NY (fun s => s^-1 *: P (s *: x)) 0.
    move=> eta eta0.
    pose e := eta/(4*(C+1)).
    have e0 : 0 < e by rewrite /e divr_gt0 //; lra.
    have [K [d [K0 [d0 near]]]] := along e e0.
    pose b := Num.min d (Num.min 1 (eta/(4*(K+1)))).
    have b0 : 0 < b by rewrite /b !lt_min d0 ltr01 divr_gt0 //; lra.
    exists b; split=> // s /andP[norm0 small_s].
    have [s_d [s_one s_K]] : `|s| < d /\ `|s| < 1 /\ `|s| < eta/(4*(K+1)).
      by move: small_s; rewrite /b !lt_min=> /andP[a /andP[b' c]]; split.
    have range : 0 < `|s| < d by rewrite norm0 s_d.
    have value : NY (P (s *: x)) <= C*e*`|s| + K*`|s|^+k.+1.
      case: (leP 0 s)=> sign; first by rewrite (ger0_norm sign); rewrite (ger0_norm sign) in range; exact: near.
      have neg_x : NX (-x) <= 1/2.
        have same : -x = (-1:R) *: x by rewrite scaleNr scale1r.
        by rewrite same (real_seminorm_scale hNX.1) normrN normr1 mul1r.
      have same : s *: x = `|s| *: (-x) by rewrite (ltr0_norm sign) scaleNr scalerN opprK.
      by rewrite same; exact: near.
    rewrite subr0 (real_seminorm_scale hNY.1) normfV.
    have inverse0 : 0 <= `|s|^-1 by rewrite invr_ge0 normr_ge0.
    have bound := @ler_wpM2l R `|s|^-1 inverse0 _ _ value.
    have cancel : `|s|^-1*(C*e*`|s| + K*`|s|^+k.+1) = C*e + K*`|s|^+k.
      rewrite exprS mulrDr.
      have regroup : `|s|^-1*(C*e*`|s|) + `|s|^-1*(K*(`|s|*`|s|^+k)) =
        (`|s|^-1*`|s|)*(C*e + K*`|s|^+k) by ring.
      by rewrite regroup mulVf ?gt_eqF // mul1r.
    rewrite cancel in bound.
    have power : `|s|^+k <= `|s|.
      have h := @ler_wiXn2l R `|s| (ltW norm0) (ltW s_one) k 1%N k0.
      by rewrite expr1 in h.
    have estimate := le_trans bound (lerD (lexx _) (ler_wpM2l K0 power)).
    have e_denom : 0 < 4*(C+1) by lra.
    have factor : 4*((C+1)*e) = eta.
      have rearrange : 4*((C+1)*e) = e*(4*(C+1)) by ring.
      by rewrite rearrange /e divfK ?lt0r_neq0.
    have C_le : C <= C+1 by rewrite lerDl ler01.
    have C_small : C*e <= eta/4.
      rewrite ler_pdivlMr ?ltr0n // [C*e*4]mulrC -factor.
      exact: (@ler_wpM2l R 4 (ler0n R 4) _ _ (ler_wpM2r (ltW e0) C_le)).
    rewrite ltr_pdivlMr in s_K; last by lra.
    have K_small : K*`|s| < eta/4 by have := normr_ge0 s; nra.
    by lra.
  exact: (punctured_norm_limit_unique hNY limit other).
apply: hom_ext=> x.
pose c := (2*(NX x+1))^-1.
have NX0 := real_seminorm_nonnegative hNX.1 x.
have positive : 0 < 2*(NX x+1) by lra.
have c0 : 0 < c by rewrite /c invr_gt0.
have in_ball : NX (c *: x) <= 1/2.
  rewrite (real_seminorm_scale hNX.1) (ger0_norm (ltW c0)) /c.
  have cancel : (1/2)*(2*(NX x+1)) = NX x+1.
    by rewrite div1r mulrA mulVf ?pnatr_eq0 // mul1r.
  by rewrite mulrC ler_pdivrMr // cancel lerDl.
have vanish := zero_on_half _ in_ball.
rewrite (linZ (hom_linear A)) in vanish.
have unscale := congr1 (fun y : Y => c^-1 *: y) vanish.
by rewrite scalerA mulVf ?gt_eqF // scale1r scaler0 in unscale; rewrite hom_zeroE.
Qed.

End ComparisonDyadicCentre.
