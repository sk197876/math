(** OpenAI (2026), Lemma 7.2. The data for one propagation step. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.

From OpenAI2026aer Require Import FailureRateCost FailurePassage FailurePath.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FailureRatePassage.
Variable R : realType.

Variable m : nat.
Variables (A H : R -> R) (a b K ell C B P U e t X Y : R).
Local Notation lo := (a* ell).
Local Notation hi := (b* ell).

(** Source for [aer_failure_rate_passage]: blueprint ce:failed,
    eq:ce:limitfrequency. Compare the signed mass at the
    endpoints with the uniform and the local height bounds.
    Use one constant for both mass and height. *)
Theorem aer_failure_rate_passage :
    0 < a -> 0 < ell -> 0 < lo <= hi -> hi <= K* lo -> hi <= ell ->
    0 <= C -> 0 <= B -> 0 < P ->
    C/a^+m <= U -> B/a^+m <= U -> P <= U ->
    0 <= e -> 0 <= X -> 0 <= Y ->
    X <= P* H hi -> H lo <= P* Y ->
    (exists x, A hi = x/hi^+m /\ `|x| <= hi^+2*(C* t^+2* ell^+m)) ->
    (exists x, A lo = x/lo^+m /\ `|x| <= lo^+2*(B*(Y/ell^+2)* ell^+m)) ->
    (forall r, lo <= r <= hi -> @aer_failure_path R m%:R e A H r) ->
    @aer_failure_passage R m%:R K U e (t^+2* ell^+2) X Y.
Proof.
move=> ap ep ab step be cn bn pp price1 price2 pu en xn yn wide local0
  [x0 [at0 cost0]] [x1 [at1 cost1]] path.
have hb := (andP ab).2.
have un := le_trans (ltW pp) pu.
have hn : 0 <= H hi by rewrite -(ler_pM2l pp) mulr0; exact (le_trans xn wide).
have large : U* Y <= U*(Y+e) by apply: (ler_wpM2l un); rewrite lerDl.
exists lo,hi,A,H; split=> //.
- rewrite at0.
  exact (@aer_failure_rate_outer R m a ell hi ap ep (introT andP (conj hb be))
    x0 C t U cn price1 cost0).
- exact (le_trans wide (ler_wpM2r hn pu)).
split=> //.
- exact (le_trans (le_trans local0 (ler_wpM2r yn pu)) large).
rewrite at1; apply: le_trans _ large.
exact (@aer_failure_rate_inner R m a ell lo ap ep
  (introT andP (conj (le_refl lo) (le_trans hb be))) x1 B Y U bn yn price2 cost1).
Qed.
End FailureRatePassage.
