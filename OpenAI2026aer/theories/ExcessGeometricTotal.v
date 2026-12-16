(** OpenAI (2026), Section 5.3.
    Collect the four chart errors in the two height tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import ExcessGeometric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessGeometricTotal.
Variable R : realType.

(** Source for [aer_excess_geometric_constant]: blueprint
    eq:lt:horizontal-height-error and eq:lt:normal-error.
    The same coefficient suffices for either test. *)
Definition aer_excess_geometric_constant (n : nat) : R := 60+10*n%:R.

Variables (n : nat) (s g a e b t B : R).
Local Notation U := (aer_excess_geometric_budget s g a e b t).
Local Notation K := (aer_excess_geometric_constant n).

(** Source for [aer_excess_geometric_total]: blueprint
    eq:ex:moment-derivative and eq:ex:radial-bound. Give both
    estimates since the mixed flux occurs in Lemma 6.2. *)
Theorem aer_excess_geometric_total (h j c d : R) :
    0 <= g -> 0 <= B -> 0 <= U ->
    `|a*h| <= (27+10*n%:R)*B*U -> `|j| <= 4*B*U ->
    s^+2*(g* `|c|) <= 24*B*U -> s^+2* `|d| <= 4*B*U ->
    `|a*h+j|+s^+2* `|g*c+d| <= K*B*U.
Proof.
move=> gn bn un first cross last grad.
have high := lerD (ler_normD (a*h) j) (ler_wpM2l (sqr_ge0 s) (ler_normD (g*c) d)).
rewrite [`|g*c|]normrM (ger0_norm gn) mulrDr in high.
apply: (le_trans high).
apply: (le_trans (lerD (lerD first cross) (lerD last grad))).
rewrite /aer_excess_geometric_constant.
have le : 0 <= B*U := mulr_ge0 bn un.
have eqn (m : R) :
    (27+10* m)*B*U+4*B*U+(24*B*U+4*B*U)+B*U = (60+10* m)*B*U by ring.
by rewrite -(eqn n%:R) lerDl.
Qed.

(** Source for [aer_excess_geometric_split]: blueprint
    eq:ex:moment-derivative. Separate the quadratic weight on
    the energy from the transition of the fixed spatial cut-off. *)
Lemma aer_excess_geometric_split :
    K*B*U = K*B*(g*a)+s^+2*(K*B*(b*e))+s^+2*(K*B*(t*(1+e))).
Proof. by rewrite /aer_excess_geometric_budget; ring. Qed.

(** Source for [aer_excess_pair_bound]: blueprint
    eq:lt:height-gaussian. The horizontal and the normal tests
    are integrated separately. Their integrals vanish. *)
Theorem aer_excess_pair_bound (x y r j p q D E C : R) :
    `|x+(y+s^+2*r)-D| <= C ->
    `|j|+s^+2* `|p| <= E ->
    x+q+((y+j)+s^+2*(r+p)) <= D+q+(C+E).
Proof.
move=> le err.
have sq := ler_wpM2l (sqr_ge0 s) (ler_norm p).
have ha := le_trans (lerD (ler_norm j) sq) err.
have step := le_trans (ler_norm _) le.
rewrite {1}[s^+2*(_+_)]mulrDr.
lra.
Qed.

(** Source for [aer_excess_flux_bound]: blueprint eq:pk:flux-lower.
    Keep the normal test alone to estimate the signed flux. *)
Theorem aer_excess_flux_bound (f r p C E : R) :
    `|s^+2*r-(s^+2*C-2*s^+2*f)| <= E ->
    2*s^+2*f + s^+2*(r+p) + (E+s^+2* `|p|) >= s^+2*C.
Proof.
move=> le.
rewrite ler_norml in le; have low := (andP le).1.
have dn := ler_wpM2l (sqr_ge0 s) (ler_norm (-p)).
rewrite normrN mulrN in dn; rewrite mulrDr.
lra.
Qed.
End ExcessGeometricTotal.
