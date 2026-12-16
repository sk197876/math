(** OpenAI (2026), Lemma 6.2. Estimates on the comparison ball. *)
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

Section FluxAveragePrice.
Variable R : realType.

(** Source for [aer_flux_average_price]: blueprint eq:pk:moment-dilation.
    Here v is the reference volume of the patch. The constant
    H is twice the m-th power of the Lipschitz bound. *)
Lemma aer_flux_average_price (L z v H : R) :
    2 <= L -> 2* H <= L -> 0 < H -> 0 < z -> 0 < v ->
    L^+2* z^+2 < L^+4* z^+2/v*(v/2/H).
Proof.
move=> size cost hp zp vp.
have lp := lt_le_trans (ltr0n R 2) size.
have le : 2* H < L^+2.
  apply: le_lt_trans cost _; rewrite expr2 -[L in L < _]mul1r ltr_pM2r //.
  exact (lt_le_trans (ltac:(by rewrite ltr1n) : (1:R) < 2) size).
have eqn : L^+4* z^+2/v*(v/2/H) = L^+2* z^+2*(L^+2/(2* H)).
  field; by rewrite ?gt_eqF // ?andbT.
rewrite eqn.
have pos := mulr_gt0 (exprn_gt0 2 lp) (exprn_gt0 2 zp).
by rewrite ltr_pMr // ltr_pdivlMr
  ?mulr_gt0 ?ltr0n // mul1r.
Qed.

(** Source for [aer_flux_average_square]: blueprint eq:pk:moment-dilation.
    The weight at any point in the entire patch costs a fixed
    power of L. The volume factor cancels. *)
Lemma aer_flux_average_square (L z v U a : R) (k : nat) :
    1 <= L -> 0 < z -> 0 < v ->
    U <= L^+4* z^+2/v -> a^+2 <= L^+k* v* U ->
    a <= L^+(k+4)* z.
Proof.
move=> l1 zp vp small lower.
have lp := lt_le_trans ltr01 l1.
have cap := le_trans lower
  (ler_wpM2l (ltW (mulr_gt0 (exprn_gt0 k lp) vp)) small).
have id : L^+k* v*(L^+4* z^+2/v) = L^+(k+4)* z^+2.
  rewrite exprD; field; exact (lt0r_neq0 vp).
rewrite id in cap.
have big : 1 <= L^+(k+4) by have h := ler_weXn2l l1 (leq0n (k+4)); rewrite expr0 in h.
have le : L^+(k+4) <= (L^+(k+4))^+2.
  by rewrite expr2 -{1}(mul1r (L^+(k+4)));
     exact (ler_wpM2r (le_trans ler01 big) big).
rewrite leNgt; apply/negP=> high.
have nn := mulr_ge0 (le_trans ler01 big) (ltW zp).
have step : (L^+(k+4)* z)^+2 < a^+2 by rewrite (ltrXn2r 2 nn high).
rewrite exprMn in step.
by move: (lt_le_trans step (le_trans cap (ler_wpM2r (sqr_ge0 z) le))); rewrite ltxx.
Qed.
End FluxAveragePrice.
