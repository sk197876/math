(** OpenAI (2026), Lemma 6.3. First stopping cubes. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PackingForest.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

(** Source for [aer_packing_forest]: blueprint pk:packing.
    Two meeting cubes are ordered by depth. The use of
    half-open cubes gives uniqueness also on their faces. *)
Definition aer_packing_forest :=
  forall i j, (depth i <= depth j)%N ->
    forall x, Q i x -> Q j x ->
    Q j `<=` Q i /\ (depth i = depth j -> i = j).

(** Source for [aer_packing_first]: blueprint pk:new-maximal
    and pk:new-retrace. Take the first qualifying cube
    on each branch. *)
Definition aer_packing_first (A : set J) :=
  [set i | A i /\ forall j, A j -> Q i `<=` Q j -> (depth i <= depth j)%N].

Hypothesis forest : aer_packing_forest.
Local Notation fstQ := (aer_packing_first).
Local Notation region A := (\bigcup_(i in A) Q i).

(** Source for [aer_packing_ancestor]: blueprint pk:new-maximal.
    The minimum depth belongs to an entire cube containing
    the given cube. *)
Lemma aer_packing_ancestor (A : set J) i :
    A i -> exists j, fstQ A j /\ Q i `<=` Q j.
Proof.
move=> ai.
pose P n := `[<exists j, [ /\ A j, Q i `<=` Q j & depth j = n ]>].
have ex : exists n, P n.
  exists (depth i); apply/asboolP; exists i; split=> //; by move=> x hx.
have [n /asboolP[j [aj sub eqn]] least] := @ex_minnP P ex.
exists j; split=> //; split=> // k ak link.
rewrite eqn; apply: least; apply/asboolP; exists k; split=> //.
by move=> x hx; exact (link _ (sub _ hx)).
Qed.

(** Source for [aer_packing_first_cover]: blueprint pk:new-retrace.
    The first cubes have the same union as the family. *)
Lemma aer_packing_first_cover (A : set J) : region (fstQ A) = region A.
Proof.
apply/seteqP; split=> x [i ai hi].
- by exists i; [exact ai.1|exact hi].
have [j [aj sub]] := aer_packing_ancestor ai.
by exists j; [exact aj|exact (sub x hi)].
Qed.

(** Source for [aer_packing_first_disjoint]: blueprint
    pk:new-maximal. Distinct first cubes are disjoint. *)
Lemma aer_packing_first_disjoint (A : set J) i j :
    fstQ A i -> fstQ A j -> i != j ->
    forall x, Q i x -> Q j x -> False.
Proof.
move=> [ai mi] [aj mj] /eqP ne x qi qj.
case: (leqP (depth i) (depth j))=> le.
- have [sub eqn] := @forest i j le x qi qj.
  apply: ne; apply: eqn; by apply/eqP; rewrite eqn_leq le (mj i ai sub).
have [sub _] := @forest j i (ltnW le) x qj qi.
by move: le; rewrite ltnNge (mi j aj sub).
Qed.
End PackingForest.
