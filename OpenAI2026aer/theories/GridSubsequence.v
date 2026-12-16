(** OpenAI (2026), Lemma 6.3. Passing from many visits to one chain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.
From OpenAI2026aer Require Import GridReturns PackingTerminal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridSubsequence.
Variables (X : choiceType) (J : countType).
Variables (T : finType) (f : nat -> T) (v : nat -> J).
Variables (Q : T -> J -> set X) (A : T -> set J).
Variable R : realType.
Variables (d : T -> J -> R) (S : R) (D : set X).
Local Notation final t := (@aer_packing_terminal X J (Q t) R (A t) (d t) S).
Local Open Scope nat_scope.
Variable r : nat.
Hypothesis hit : forall i, i < r -> A (f i) (v i) /\ D `<=` Q (f i) (v i).
Hypothesis nested : forall i j, i < j -> j < r -> f i = f j ->
  Q (f i) (v i) `<=` Q (f i) (v j) /\ (S* d (f i) (v j) <= d (f i) (v i))%R.

(** Source for [aer_grid_subsequence]: blueprint pk:completion.
    Within one grid read the witnesses in the reverse
    order of their radii. The smallest cube is terminal.
    Only witnesses in the indicated interval enter. *)
Lemma aer_grid_subsequence t i h n :
    i+h <= r -> n < aer_grid_returns f t i h ->
    exists l, [ /\ i <= l < r, f l = t & final t n (v l) ].
Proof.
elim: h i n=> [i n _|h ih i n room] /=; first by rewrite ltn0.
rewrite addnS -addSn in room.
have ir : i < r := leq_trans (leq_addr _ _) room.
case: ifP=> same.
- have eqn := esym (eqP same).
  have ai := (@hit _ ir).1; rewrite eqn in ai.
  rewrite add1n; case: n=> [|n] step.
  + by exists i; split=> //; rewrite leqnn.
  have [l [/andP[il lr] fl prev]] := ih i.+1 n room step.
  have [sub gap] := @nested i l il lr (etrans eqn (esym fl)).
  rewrite eqn in sub gap.
  exists i; split=> //; first by rewrite leqnn.
  split=> //; exists (v l); by split.
rewrite add0n=> step.
have [l [/andP[il lr] fl prev]] := ih i.+1 n room step.
exists l; split=> //; by rewrite (ltnW il) lr.
Qed.

(** Source for [aer_grid_terminal_cover]: blueprint
    eq:pk:pack:conclusion. If the same set lies in each
    of the witness cubes then a terminal cube contains
    that set in at least one grid. *)
Theorem aer_grid_terminal_cover n :
    #|T|* n < r -> exists t j, final t n j /\ D `<=` Q t j.
Proof.
move=> many.
have [t count] := @aer_grid_frequent T f n r many.
have [l [/andP[_ lr] eqn last]] := @aer_grid_subsequence t 0 r n (leqnn r) count.
exists t,(v l); by split=> //; rewrite -eqn; exact (@hit _ lr).2.
Qed.
End GridSubsequence.
