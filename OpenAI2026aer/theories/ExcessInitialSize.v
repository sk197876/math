(** OpenAI (2026), Section 5.4. The polynomial cost of the initial moment. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates NearHitRates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessInitialSize.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Variables (m k : nat) (P F : R).
Local Notation a := (F^+2).
Local Notation N := (3* m+30)%N.
Local Notation B := (P^+N).
Local Notation M := (P^+k).
Hypotheses (fp : 1 <= F) (cap : F <= P) (large : 8 <= P).

(** Source for [aer_excess_initial_size]: blueprint ex:initialization.
    The price B absorbs the volume of the enlarged ball.
    The exponent depends only on the base dimension. *)
Theorem aer_excess_initial_size :
    [ /\ 8 <= B, P <= B, (2*a)^+m <= B, P*(2*a)^+m <= B &
      P*(a^+9*P^+6) <= B ].
Proof.
have p1 := le_trans fp cap; have pn := le_trans ler01 p1.
have f0 := le_trans ler01 fp.
have power (i : nat) (hi : (i <= N)%N) := ler_weXn2l p1 hi.
have lo (i : nat) (hi : (i <= 30)%N) : (i <= N)%N :=
  leq_trans hi (leq_addl _ _).
have first : P <= B by rewrite -[leLHS]expr1; exact (power 1 (lo 1 isT)).
have size0 : 2*a <= P^+3.
  rewrite [P^+3]exprS.
  exact (ler_pM (ler0n R 2) (sqr_ge0 F) (le_trans (ltac:(by rewrite ler_nat) : (2:R) <= 8)
    large) (lerXn2r 2 f0 pn cap)).
have vol := lerXn2r m (mulr_ge0 (ler0n R 2) (sqr_ge0 _)) (exprn_ge0 _ pn) size0.
rewrite -exprM in vol.
have step : P*(2*a)^+m <= B.
  apply: (le_trans (ler_wpM2l pn vol)); rewrite -exprS.
  by apply: power; rewrite -addn1 leq_add2l.
split=> //.
- exact (le_trans large first).
- exact (le_trans (ler_peMl (exprn_ge0 m (mulr_ge0 (ler0n R 2) (sqr_ge0 _))) p1) step).
have hi := lerXn2r 9 (sqr_ge0 F) (sqr_ge0 P) (lerXn2r 2 f0 pn cap).
apply: (le_trans (ler_wpM2l pn (ler_wpM2r (exprn_ge0 6 pn) hi))).
by rewrite -exprM -exprD -exprS; apply: power; apply: lo.
Qed.

(** Source for [aer_excess_initial_entry]: blueprint ex:initialization.
    For multiplicity one use factor zero. Otherwise the
    exponential with coefficient six is paid by P to
    the sixth power. *)
Theorem aer_excess_initial_entry (q C C1 r s : R) :
    0 <= q -> 0 <= C1 -> 0 <= r <= P^+6 ->
    320*q+8*C1 <= P -> 2*C <= P -> 0 <= s ->
    [ /\ 0 <= q*(10*(32*(a^+9*r)*s))+8*C1*a^+9*s,
      q*(10*(32*(a^+9*r)*s))+8*C1*a^+9*s <= B*s &
      2*C*a^+9*s <= B*s ].
Proof.
move=> qn cn /andP[rn rt] price cost sn.
have [big first _ _ last] := aer_excess_initial_size.
have p1 := le_trans fp cap; have pn := le_trans ler01 p1.
have an := exprn_ge0 9 (sqr_ge0 F).
have hi := ler_peMr an (exprn_ege1 6 p1).
have scaled := ler_wpM2l (mulr_ge0 (ler0n R 320) qn) (ler_wpM2l an rt).
have eqn : q*(10*(32*(a^+9*r)*s)) = 320*q*(a^+9*r)*s by ring.
rewrite eqn; split.
- exact (addr_ge0 (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 320) qn)
    (mulr_ge0 an rn)) sn) (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 8) cn) an) sn)).
- rewrite -mulrDl; apply: (ler_wpM2r sn).
  apply: (le_trans _ last).
  apply: (le_trans (lerD scaled (ler_wpM2l (mulr_ge0 (ler0n R 8) cn) hi))).
  rewrite -mulrDl; exact (ler_wpM2r (mulr_ge0 an (exprn_ge0 6 pn)) price).
apply: (ler_wpM2r sn).
exact (le_trans (ler_wpM2r an cost) (le_trans (ler_wpM2l pn hi) last)).
Qed.

(** Source for [aer_excess_initial_total]: blueprint ex:initialization.
    The uncut threshold supplies the conversion from J
    to the initial value I of the envelope. *)
Theorem aer_excess_initial_total (b h L J I U : R) :
    (N*7+2 <= k)%N -> b <= P -> h <= P*J ->
    0 <= I -> 0 <= J -> J <= L*I -> L <= P ->
    U <= (b+B^+7)*J+h -> U <= M*I.
Proof.
move=> enough bp tail inn jn low0 lp upper.
have p1 := le_trans fp cap; have pn := le_trans ler01 p1.
have [_ pb _ _ _] := aer_excess_initial_size.
have b1 := le_trans p1 pb.
have bn := le_trans ler01 b1.
have p7 : P <= B^+7.
  by apply: (le_trans pb); rewrite -[leLHS]expr1; exact (ler_weXn2l b1 (isT : (1 <= 7)%N)).
have cost : b+B^+7+P <= B^+7*P.
  have bound := ler_wpM2l (exprn_ge0 7 bn) large.
  by rewrite mulrC in bound; lra.
apply: (le_trans upper); apply: (le_trans (lerD (lexx _) tail)).
rewrite -mulrDl.
apply: (le_trans (ler_wpM2r jn cost)).
apply: (le_trans (ler_wpM2l (mulr_ge0 (exprn_ge0 _ bn) pn) (le_trans low0
  (ler_wpM2r inn lp)))).
rewrite mulrA -exprM -!exprSr; apply: (ler_wpM2r inn).
by apply: (ler_weXn2l p1); rewrite -addn2.
Qed.
End ExcessInitialSize.
