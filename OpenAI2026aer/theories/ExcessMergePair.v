(** OpenAI (2026), Section 5. A pair of nearest wells. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.



Section ExcessMergePair.
Variables (R : realType) (X : eqType).

Local Lemma excess_minimum (Y : eqType) (s : seq Y)
    (P : pred Y) (f : Y -> R) :
    (forall x, x \in s -> ~~ P x) \/
    exists x, [ /\ x \in s, P x & forall y, y \in s -> P y -> f x <= f y ].
Proof.
elim: s=> [|x s ih]; first by left.
case: (boolP (P x))=> px.
- right; case: ih=> [none|[y [sy py best]]].
  - exists x; split=> //; first by rewrite mem_head.
    by move=> z; rewrite in_cons=> /orP[/eqP ->|sz] pz;
      [exact: lexx|move: (none z sz); rewrite pz].
  case: (leP (f x) (f y))=> le.
  - exists x; split=> //; first by rewrite mem_head.
    by move=> z; rewrite in_cons=> /orP[/eqP ->|sz] pz;
      [exact: lexx|exact (le_trans le (best _ sz pz))].
  exists y; split=> //; first by rewrite in_cons sy orbT.
  by move=> z; rewrite in_cons=> /orP[/eqP ->|sz] pz;
    [exact (ltW le)|exact (best _ sz pz)].
case: ih=> [none|[y [sy py best]]].
- left; move=> z; rewrite in_cons=> /orP[/eqP ->|sz] //.
  exact (none _ sz).
right; exists y; split=> //; first by rewrite in_cons sy orbT.
move=> z; rewrite in_cons=> /orP[/eqP ->|sz] pz; last exact (best _ sz pz).
by rewrite pz in px.
Qed.

Variables (W : seq X) (d : X -> X -> R).

(** Source for [aer_excess_merge_pair]: blueprint eq:ex:merge-rule.
    No pair is selected when the sequence contains just
    one well. *)
Theorem aer_excess_merge_pair :
    (forall u v, u \in W -> v \in W -> u = v) \/
    exists u v, [ /\ u \in W, v \in W, u != v &
      forall x y, x \in W -> y \in W -> x != y -> d u v <= d x y ].
Proof.
pose pairs := [seq (x,y) | x <- W, y <- W].
have mem x y (wx : x \in W) (wy : y \in W) : (x,y) \in pairs.
  exact (allpairs_f pair wx wy).
case: (@excess_minimum [the eqType of (X * X)%type] pairs
  (fun t => t.1 != t.2) (fun t => d t.1 t.2))=> [none|[[u v] [pair0 diff best]]].
- left=> u v wu wv.
  by have := none _ (mem _ _ wu wv); rewrite /= negbK=> /eqP.
move/allpairsP: pair0=> [[x y] [/= wx wy eqn]].
case: eqn wx wy=> <- <- wx wy.
right; exists u,v; split=> // a b wa wb neq.
exact (best _ (mem _ _ wa wb) neq).
Qed.

(** Source for [aer_excess_merge_remove]: blueprint eq:ex:merge-rule.
    Retain one well of the pair. Every other well can
    be matched to itself after the removal. *)
Theorem aer_excess_merge_remove u v :
    uniq W -> u \in W -> v \in W -> u != v ->
    let U := rem u W in
    [ /\ uniq U, (0 < size U < size W)%N,
      {subset U <= W} &
      forall x, x \in W -> exists y, y \in U /\ (x = y \/ (x = u /\ y = v)) ].
Proof.
move=> uq wu wv ne U.
have uv : v \in U by rewrite /U; apply: rem_mem=> //; rewrite eq_sym.
have first : (0 < size U)%N by case: U uv=> //.
split; first exact (rem_uniq _ uq).
- rewrite first /= /U size_rem //.
  by clear uq wv uv first U; case: W wu.
- by move=> x ux; exact (mem_rem ux).
move=> x wx; case: (eqVneq x u)=> [eqn|neq].
- by exists v; split=> //; right.
by exists x; split; [exact (rem_mem neq wx)|left].
Qed.
End ExcessMergePair.
