(** OpenAI (2026), Section 5. Loss of the coefficient at a merger. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

From OpenAI2026aer Require Import ExcessBarrier.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.



Section ExcessMerger.
Variable R : realType.
Variables (b S C : R).
Local Notation F := (@aer_excess_barrier R).
Local Notation p := (@aer_excess_offset R).
Local Notation M := (S^+2*b^+2).

(** Source for [aer_excess_merge_coefficient]: blueprint
    eq:ex:merge-k. Allow the comparison of the moments
    to cost C times the squared threshold. *)
Definition aer_excess_merge_coefficient := b+3*C*S^+2*b^+3.

(** Source for [aer_excess_merge_moment]: blueprint
    eq:ex:merge-k. Several wells before the merger give
    the lower bound for the difference between I and Z. *)
Lemma aer_excess_merge_moment (a I Z U V : R) :
    1 <= b -> 1 <= S -> 0 <= C -> 64 <= a ->
    0 <= Z <= I -> 0 <= U -> 0 <= F true b a I Z U ->
    V <= C*(U+M*I) -> V <= 3*C*S^+2*b^+3*(I-Z).
Proof.
move=> b1 s1 cn high /andP[zn zi] un old new.
have m1 : 1 <= M := mulr_ege1 (exprn_ege1 2 s1) (exprn_ege1 2 b1).
have mn := le_trans ler01 m1.
have dn : 0 <= I-Z by rewrite subr_ge0.
have pn : 1 <= a/64 by rewrite ler_pdivlMr ?ltr0n // mul1r.
have base : U+Z <= b*(I-Z).
  have an : 0 <= a^-1 by rewrite invr_ge0; lra.
  have le := mulr_ge0 an dn.
  have cap := ler_peMl zn pn.
  rewrite /aer_excess_barrier /aer_excess_inverse_coefficient
    /aer_excess_offset mulrBl in old.
  clear - old le cap; lra.
have step := ler_peMl dn b1.
have cost : I <= 2*(b*(I-Z)) by clear - un base step; lra.
have full := ler_wpM2l mn cost.
have bonus := ler_peMl (mulr_ge0 (le_trans ler01 b1) dn) m1.
apply: (le_trans new).
rewrite (_ : 3*C*S^+2*b^+3*(I-Z) = C*(3*(M*(b*(I-Z))))); last by ring.
apply: ler_wpM2l=> //.
rewrite [M*(2*_)]mulrCA in full.
clear - full bonus base zn.
lra.
Qed.

(** Source for [aer_excess_merger]: blueprint eq:ex:merge-k.
    Replacing two wells by either of them preserves the
    comparison, including the last merger. *)
Theorem aer_excess_merger (multi : bool) (a I Z U V : R) :
    1 <= b -> 1 <= S -> 0 <= C -> 64 <= a ->
    0 <= Z <= I -> 0 <= U -> 0 <= F true b a I Z U ->
    V <= C*(U+M*I) ->
    0 <= F multi aer_excess_merge_coefficient a I Z V.
Proof.
move=> b1 s1 cn high zi un old new.
have cap := aer_excess_merge_moment b1 s1 cn high zi un old new.
have offset : p multi a <= p true a.
  rewrite /aer_excess_offset; case: multi=> //.
  have nn : 0 <= (a^+2)^-1 by rewrite invr_ge0 sqr_ge0.
  clear - high nn; lra.
have low := ler_wpM2r (andP zi).1 offset.
rewrite /aer_excess_barrier /aer_excess_inverse_coefficient in old *.
rewrite /aer_excess_merge_coefficient addrAC mulrDl.
clear - un old cap low.
lra.
Qed.
End ExcessMerger.
