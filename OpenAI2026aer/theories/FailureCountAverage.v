(** OpenAI (2026), Lemma 7.2. Identification of the multiplicity by a single test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import InwardInteger.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureCountAverage.
Variable R : realType.

(** Source for [aer_failure_count_actual]: blueprint ce:failed.
    Compare the horizontal integral with its value after
    nearest point projection. *)
Lemma aer_failure_count_actual (A B J H V D q : R) :
    0 < H -> 0 < J ->
    `|A-H*(q* J)| <= D* H -> `|B-A| <= D*(V* H) ->
    D*(1+V) <= J/4 -> `|B/(J* H)-q| <= 1/4.
Proof.
move=> hp jp mass close small.
have high := mulr_gt0 jp hp.
have comp := le_trans (ler_normD (B-A) (A-H*(q* J))) (lerD close mass).
have eqn : B-A+(A-H*(q* J)) = B-q*(J* H) by ring.
have eqn2 : D*(V* H)+D* H = D*(1+V)* H by ring.
rewrite eqn eqn2 in comp.
have shift : B/(J*H)-q = (B-q*(J*H))/(J*H) by rewrite mulrBl mulfK ?gt_eqF.
rewrite shift normrM normfV
  (gtr0_norm high) ler_pdivrMr //.
apply: le_trans comp _; apply: le_trans (ler_wpM2r (ltW hp) small) _.
have eq0 : J/4*H = 1/4*(J*H) by ring.
by rewrite eq0.
Qed.

(** Source for [aer_failure_count_nearest]: blueprint ce:failed,
    eq:ce:physicalparameters. Use the same nonnegative test
    for the reference area and the projected mass. The
    error proportional to the selected count is retained. *)
Lemma aer_failure_count_nearest (B I J H e q : R) :
    0 < H -> 0 < J -> 0 <= e -> 0 <= q ->
    J* H <= I <= (1+e)*(J* H) ->
    `|B-q* I| <= (e*(1+q))*(J* H) ->
    `|B/(J* H)-q| <= (2* e)*(1+q).
Proof.
move=> hp jp en qn /andP[lo hi] close.
have high := mulr_gt0 jp hp.
have rem : `|I-J* H| <= e*(J* H).
  rewrite (ger0_norm ((ltac:(by rewrite subr_ge0) : 0 <= I-J* H))) lerBlDr addrC.
  by rewrite mulrDl mul1r in hi.
have le := ler_wpM2l qn rem.
have gap := le_trans (ler_normD (B-q* I) (q*(I-J* H)))
  (lerD close (ltac:(by rewrite normrM (ger0_norm qn)) : `|q*(I-J* H)| <= q*(e*(J* H)))).
have eqn : B-q* I+q*(I-J* H) = B-q*(J* H) by ring.
rewrite eqn in gap.
have shift : B/(J*H)-q = (B-q*(J*H))/(J*H) by rewrite mulrBl mulfK ?gt_eqF.
rewrite shift normrM normfV
  (gtr0_norm high) ler_pdivrMr //.
apply: le_trans gap _.
have eqn2 : 2* e*(1+q)*(J* H) = (e*(1+q))*(J* H)+q*(e*(J* H))+e*(J* H) by ring.
by rewrite eqn2 lerDl mulr_ge0 // ltW.
Qed.
End FailureCountAverage.
