(** OpenAI (2026), Lemma 6.3. Full cubes at the end of a chain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.
From OpenAI2026aer Require Import PackingForest PackingGeneration PackingRetrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PackingTerminal.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Hypothesis forest : aer_packing_forest Q depth.
Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation fstQ := (@aer_packing_first X J Q depth).
Local Notation region A := (\bigcup_(i in A) Q i).
Local Open Scope ereal_scope.
Variables (A : set J) (d : J -> R) (L : R).

Variable S : R.
Local Notation gen := (@aer_packing_generation X J Q depth R A d L).
Local Notation retrace := (@aer_packing_retrace X J Q R A d).

(** Source for [aer_packing_terminal]: blueprint eq:pk:pack:conclusion.
    Index n counts the strict steps in a chain of n plus
    one marked cubes. The last cube is retained in full. *)
Fixpoint aer_packing_terminal (n : nat) (i : J) : Prop :=
  if n is m.+1 then
    A i /\ exists j, [ /\ aer_packing_terminal m j,
        Q i `<=` Q j & (S* d j <= d i)%R ]
  else A i.

Local Notation terminal := aer_packing_terminal.

(** Source for [aer_packing_terminal_marked]: blueprint
    eq:pk:pack:conclusion. *)
Lemma aer_packing_terminal_marked n i : terminal n i -> A i.
Proof. by case: n=> // n [ai _]. Qed.

(** Source for [aer_packing_terminal_survives]: blueprint
    eq:pk:pack:induction. A chain avoiding retraces crosses
    the density threshold of each first cube. *)
Lemma aer_packing_terminal_survives (s : R) (n : nat) i :
    (0 < L)%R -> (L* s <= S)%R ->
    (forall j, A j -> (0 <= d j)%R) ->
    terminal n i ->
    forall x, Q i x -> ~ region (retrace s) x -> gen n i.
Proof.
move=> lp gap pos.
move: i; elim: n=> [|n ih] i //= [ai [j [chain sub high]]] x xi safe.
have xj := sub x xi.
have aj := @aer_packing_terminal_marked n j chain.
have member := ih j chain x xj safe.
have [h [first0 inside]] := @aer_packing_ancestor X J Q depth (gen n) j member.
have ah := @aer_packing_marked X J Q depth R A d L n h first0.1.
have low : (d h < s* d j)%R.
  rewrite ltNge; apply/negP=> small; apply: safe.
  by exists j=> //; split=> //; exists h; split.
exists h; split=> //.
split=> //; first by move=> y yi; exact (inside y (sub y yi)).
apply: lt_le_trans _ (le_trans (ler_wpM2r (pos j aj) gap) high).
by rewrite -mulrA (ltr_pM2l lp).
Qed.

(** Source for [aer_packing_terminal_cover]: blueprint
    eq:pk:pack:conclusion. This inclusion holds at every
    point of each full terminal cube. *)
Theorem aer_packing_terminal_cover s n :
    (0 < L)%R -> (L* s <= S)%R ->
    (forall j, A j -> (0 <= d j)%R) ->
    region (terminal n) `<=` region (gen n) `|` region (retrace s).
Proof.
move=> lp gap pos x [i chain xi].
case: (pselect (region (retrace s) x))=> [bad|safe]; first by right.
by left; exists i=> //; exact (@aer_packing_terminal_survives s n i lp gap pos chain x xi safe).
Qed.
End PackingTerminal.
