(** OpenAI (2026), Lemma 7.2. The constants in the comparison between mean and maximum. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureHeightPrice.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


(** Source for [aer_failure_height_seed]: blueprint ce:failed,
    after eq:ce:limits. Keep the two powers of the radius in
    the normalised height. *)
Lemma aer_failure_height_seed (M V a b r I : R) :
    0 < M -> 0 < V -> 0 < b -> 0 < r ->
    b* r <= 2* a -> a^+2* V <= M* I ->
    (1/(4* M))*(b^+2* r^+2) <= I/V.
Proof.
move=> mp vp bp rp le high.
have pos := mulr_gt0 bp rp.
have nonneg := ltW (lt_le_trans pos le).
have bound := lerXn2r 2 (ltW pos) nonneg le.
rewrite !exprMn in bound.
have n4 : (2:R)^+2 = 4 by rewrite expr2; ring.
rewrite n4 in bound.
have four := mulr_gt0 (ltr0n R 4) mp.
have comp := ler_wpM2r (ltW vp) bound.
rewrite -[leRHS]mulrA in comp.
have go := le_trans comp (ler_wpM2l (ler0n R 4) high).
rewrite ler_pdivlMr // div1r -mulrA mulrC ler_pdivrMr // [I*_]mulrC.
by rewrite -[leRHS]mulrA.
Qed.

(** Source for [aer_failure_height_price_upper]: blueprint
    eq:ce:limitfrequency. Compare the pointwise height with
    the integral divided by the volume factor. *)
Lemma aer_failure_height_price_upper (M V a I : R) :
    0 < V -> a^+2* V <= M* I -> a^+2 <= M*(I/V).
Proof.
by move=> vp le; rewrite mulrA ler_pdivlMr.
Qed.
End FailureHeightPrice.
