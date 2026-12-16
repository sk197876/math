(** Kolasiński, Lemma 9.19, eq:LGg-final. Add the quadratic
    remainders, omitted-base terms and sheet variation on the unit
    tests of the negative norm. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  NormDifferentialUP Distributions.
From MK2 Require Import NegativeNorms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayEquationDefectScale.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation hN d := (inner_norm_real_norm (IP d)).
Variable U : set (E k).
Hypothesis hU : forall x, U x -> norm_domain_interior (N k) U x.
Local Notation Test := (@distribution_test_space R (E k) (E l) _ _ (hN k) (hN l) U hU).
Local Notation DD := (@distribution_space R (E k) (E l) _ _ (hN k) (hN l) U hU).
Local Notation value := (@distribution_value R (E k) (E l) _ _ (hN k) (hN l) U hU).
Local Notation test_norm := (@mk2_6_6_test_norm R k l U hU 0 +oo%E).
Local Notation neg_norm := (@mk2_6_6_negative_norm R k l U hU 0 +oo%E).
Variables (S : DD) (s xi C1 C2 L : R).
Local Notation size := (s^+k*xi^+2).

Theorem mk2_9_19_scaled_equation_defect :
  (0 < k)%N -> 0 < s -> 0 <= C1 -> 0 <= C2 -> 0 <= L ->
  (forall theta : Test, (test_norm theta <= 1)%E ->
    `|value S theta| <= (L/2*C2+6*Num.sqrt (k%:R)*C1+k%:R*C1)*size) ->
  ((s^-k)%:E*neg_norm S <= ((C2*L+7*k%:R*C1)*xi^+2)%:E)%E.
Proof.
move=> dim s0 C10 C20 L0 estimate.
have one_k : (1:R) <= k%:R by rewrite ler1n.
have k0 : (0:R) <= k%:R := ler0n R k.
have sqk : Num.sqrt (k%:R : R) <= k%:R.
  rewrite -(ler_sqr (sqrtr_ge0 _) k0) sqr_sqrtr // expr2.
  have product := @ler_wpM2r R (k%:R) k0 _ _ one_k.
  by rewrite mul1r in product.
have half_L : L/2 <= L.
  by rewrite ler_pdivrMr ?ltr0n // -{1}(mulr1 L) ler_wpM2l ?ler1n.
have size0 := mulr_ge0 (exprn_ge0 k (ltW s0)) (sqr_ge0 xi).
have num : L/2*C2+6*Num.sqrt (k%:R)*C1+k%:R*C1 <= C2*L+7*k%:R*C1.
  have first := @ler_wpM2r R C2 C20 _ _ half_L.
  have next := @ler_wpM2r R C1 C10 _ _ (@ler_wpM2l R 6 (ler0n R 6) _ _ sqk).
  have combined := lerD (lerD first next) (lexx (k%:R*C1)).
  have regroup : L*C2+6*k%:R*C1+k%:R*C1 = C2*L+7*k%:R*C1 by ring.
  by rewrite regroup in combined.
have bound : (neg_norm S <= ((C2*L+7*k%:R*C1)*size)%:E)%E.
  apply/(@mk2_6_6_negative_norm_le R k l U hU 0 +oo%E).
  move=> theta unit.
  exact: le_trans (estimate theta unit) (@ler_wpM2r R size size0 _ _ num).
have inverse0 : 0 <= s^-k by rewrite invr_ge0 exprn_ge0 ?ltW.
have inverse_E0 : (0 <= (s^-k)%:E)%E by rewrite lee_fin.
have scaled := lee_wpmul2l inverse_E0 bound.
have cancel : s^-k*((C2*L+7*k%:R*C1)*size) = (C2*L+7*k%:R*C1)*xi^+2.
  have reordered : s^-k*((C2*L+7*k%:R*C1)*(s^+k*xi^+2)) =
      (s^-k*s^+k)*((C2*L+7*k%:R*C1)*xi^+2) by ring.
  have power_neq : s^+k != 0 by rewrite (gt_eqF (exprn_gt0 k s0)).
  by rewrite reordered (mulVf power_neq) mul1r.
by rewrite -EFinM cancel in scaled.
Qed.

End DecayEquationDefectScale.
