(** OpenAI (2026), Lemma 7.2. The count of the fitting disk. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import InwardInteger FailureCountAverage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureCountUnique.
Variable R : realType.

(** Source for [aer_failure_count_unique]: blueprint
    ce:failed and eq:ce:physicalparameters. The lower bound
    for the integral of the test is independent of the
    horizontal centre and the radius of the disk. *)
Theorem aer_failure_count_unique (j Q m : nat) (e C D V c ell A B I J : R) :
    0 < ell -> 0 < c -> c <= J -> 0 <= e -> 0 <= C ->
    2* e*(1+Q%:R) <= 1/4 -> D*(1+V) <= c/4 -> (1+C)^+m <= 1+e ->
    `|A-ell^+m*(Q%:R* J)| <= D* ell^+m -> `|B-A| <= D*(V* ell^+m) ->
    J <= (ell^-1)^+m* I -> I <= ((1+C)* ell)^+m* J ->
    `|B-j%:R* I| <= (e*(1+j%:R))*(c* ell^+m) -> j = Q.
Proof.
move=> ep cp low en cn tiny small growth actual move0 lower upper nearest.
have hp := exprn_gt0 m ep.
have jp := lt_le_trans cp low.
have lev := ler_wpM2r (ltW hp) low.
have area : J* ell^+m <= I <= (1+e)*(J* ell^+m).
  apply/andP; split.
  - by rewrite exprVn mulrC ler_pdivlMr // in lower.
  rewrite exprMn -mulrA [ell^+m* J]mulrC in upper.
  exact (le_trans upper (ler_wpM2r (ltW (mulr_gt0 jp hp)) growth)).
have price := mulr_ge0 en (addr_ge0 ler01 (ler0n R j)).
have one := aer_failure_count_actual hp jp actual move0
  (le_trans small (ler_wpM2r (ltac:(by rewrite invr_ge0 ler0n) : (0:R) <= 4^-1) low)).
have two := aer_failure_count_nearest hp jp en (ler0n R j) area
  (le_trans nearest (ler_wpM2l price lev)).
exact (aer_inward_selected_integer (mulr_ge0 (ler0n R 2) en) tiny two one).
Qed.
End FailureCountUnique.
