(** Kolasiński, Lemma 10.13(1). Compare the polynomial value
    at the cylinder centre with the vertical coordinate of the
    point furnished by the square-height estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import RealNormUP MeasureUP MeasureSubsetIntegral SummableRealFunctionUP.
From MK2 Require Import ComparisonDyadicWitness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicCentreBridge.
Variables (R : realType) (X : choiceType) (Y Z : lmodType R).
Variables (NY : Y -> R) (NZ : Z -> R).
Hypotheses (hNY : is_real_norm NY) (hNZ : is_real_norm NZ).
Variables (mu : set X -> \bar R) (m k : nat) (p : X -> Y) (q : X -> Z) (P : Y -> Z).
Variables (A : R -> set X) (C rho L : R).
Local Notation err z := (NZ (q z-P (p z))).
Local Notation small e x s := (A s `&` [set z : X |
  (NY (p z-s *: x) < e*s)%R /\ (NZ (q z) < e*s)%R]).

Theorem mk2_10_13_comparison_dyadic_centre_values :
  is_measure mu -> 0 < rho -> 0 < C -> 0 <= L ->
  (forall x y, NY x <= 1 -> NY y <= 1 -> NZ (P x-P y) <= L*NY (x-y)) ->
  (forall s, 0 < s < rho -> measure_measurable mu (A s) /\ exists w : R,
    is_measure_subset_integral mu (A s) (real_total_integrand (fun z => (err z)^+2)) w%:E /\
    w <= C*s^+(m+2*k.+1)) ->
  (forall e, 0 < e -> e < 1/8 -> exists eta r,
    0 < eta /\ 0 < r /\ forall x s, NY x <= 1/2 -> 0 < s < r ->
      ((eta*s^+m)%:E <= mu (small e x s))%E) ->
  forall epsilon, 0 < epsilon -> exists K delta, 0 <= K /\ 0 < delta /\
    forall x s, NY x <= 1/2 -> 0 < s < delta ->
      NZ (P (s *: x)) <= (1+L)*epsilon*s+K*s^+k.+1.
Proof.
move=> measure_mu rho0 C0 L0 lip height cylinder epsilon epsilon0.
pose e := Num.min epsilon (1/16).
have e0 : 0 < e by rewrite /e lt_min epsilon0 divr_gt0 ?ltr0n.
have e_eps : e <= epsilon by rewrite /e ge_min lexx.
have e16 : e <= 1/16 by rewrite /e ge_min lexx orbT.
have small16 : (1/16:R) < 1/8 by lra.
have e_small := le_lt_trans e16 small16.
have [eta [r [eta0 [r0 thick]]]] := cylinder e e0 e_small.
pose K := Num.sqrt (2*C/eta).
pose delta := Num.min rho (Num.min 1 r).
have delta0 : 0 < delta by rewrite /delta !lt_min rho0 ltr01 r0.
exists K, delta; split; first exact: sqrtr_ge0.
split; first exact delta0.
move=> x s small_x /andP[s0 small_s].
have [s_rho [s_one sr]] : s < rho /\ s < 1 /\ s < r.
  by move: small_s; rewrite /delta !lt_min=> /andP[a /andP[b c]]; split.
have range_r : 0 < s < r by rewrite s0 sr.
have range_rho : 0 < s < rho by rewrite s0 s_rho.
have [measured [w [I_w w_upper]]] := height s range_rho.
have [z [[_ [horizontal vertical]] close]] :=
  @mk2_10_13_comparison_dyadic_cylinder_point R X mu (A s) (small e x s) (fun z => err z)
    m k s C eta w measure_mu measured (fun _ hz => hz.1) s0 C0 eta0 (thick x s small_x range_r)
    (fun z _ => real_seminorm_nonnegative hNZ.1 _) I_w w_upper.
have length : NY (s *: x) <= s/2.
  rewrite (real_seminorm_scale hNY.1) (ger0_norm (ltW s0)).
  have scaled := @ler_wpM2l R s (ltW s0) _ _ small_x.
  by rewrite div1r in scaled.
have x_one : NY (s *: x) <= 1 by lra.
have p_one : NY (p z) <= 1.
  have size := @real_seminorm_triangle R Y NY hNY.1 (p z-s *: x) (s *: x).
  rewrite subrK in size.
  have hs : e*s <= s/8.
    have scaled := @ler_wpM2l R s (ltW s0) _ _ (ltW e_small).
    by rewrite [e*s]mulrC -[(8:R)^-1]div1r; exact: scaled.
  lra.
have norm_neg y : NZ (-y) = NZ y.
  have eq : -y = (-1:R) *: y by rewrite scaleNr scale1r.
  by rewrite eq (real_seminorm_scale hNZ.1) normrN normr1 mul1r.
have vertex : P (s *: x) = -(P (p z)-P (s *: x))+(-(q z-P (p z))+q z).
  by rewrite !opprB !subrK.
rewrite vertex.
have size := le_trans (real_seminorm_triangle hNZ.1 (-(P (p z)-P (s *: x))) (-(q z-P (p z))+q z))
  (lerD (lexx _) (real_seminorm_triangle hNZ.1 (-(q z-P (p z))) (q z))).
rewrite !norm_neg in size.
have difference := le_trans (lip (p z) (s *: x) p_one x_one) (ler_wpM2l L0 (ltW horizontal)).
have height_bound := lerD difference (lerD close (ltW vertical)).
have small_bound := le_trans size height_bound.
have rearrange : L*(e*s)+(K*s^+k.+1+e*s) = (1+L)*e*s+K*s^+k.+1 by ring.
rewrite rearrange in small_bound.
apply: le_trans small_bound (lerD _ (lexx _)).
have coeff0 : 0 <= 1+L := addr_ge0 ler01 L0.
exact: (@ler_wpM2r R s (ltW s0) _ _ (@ler_wpM2l R (1+L) coeff0 _ _ e_eps)).
Qed.

End ComparisonDyadicCentreBridge.
