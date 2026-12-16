(** OpenAI (2026), Lemma 6.3. Successive families of marked cubes. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction.
From OpenAI2026aer Require Import PackingForest PackingUnion.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PackingGeneration.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Hypothesis forest : aer_packing_forest Q depth.
Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation fstQ := (@aer_packing_first X J Q depth).
Local Notation region A := (\bigcup_(i in A) Q i).
Local Open Scope ereal_scope.
Variables (A : set J) (d : J -> R) (L : R).

(** Source for [aer_packing_crossing]: blueprint eq:pk:pack:payment.
    Only marked descendants enter the next generation. *)
Definition aer_packing_crossing (i : J) :=
  [set j | [ /\ A j, Q j `<=` Q i & (L* d i < d j)%R ]].

Local Notation cross := aer_packing_crossing.

(** Source for [aer_packing_generation]: blueprint pk:new-paying.
    Retain all the marked cubes below the next crossing.
    The first cubes in this family are the paying cubes
    of the next generation. *)
Fixpoint aer_packing_generation (n : nat) : set J :=
  if n is m.+1 then
    [set j | exists i, fstQ (aer_packing_generation m) i /\ cross i j]
  else A.

Local Notation gen := aer_packing_generation.

(** Source for [aer_packing_marked]: blueprint pk:new-paying.
    Every member of a paying generation is marked. *)
Lemma aer_packing_marked n : gen n `<=` A.
Proof.
case: n=> [|n] j //=; by move=> [i [_ [aj _ _]]].
Qed.

(** Source for [aer_packing_generation_cover]: blueprint
    pk:new-paying. The next family lies below the first
    cubes of the present family. *)
Lemma aer_packing_generation_cover n :
    region (gen n.+1) `<=` \bigcup_(i in fstQ (gen n)) region (cross i).
Proof.
by move=> x [j [i [mi step]] qj]; exists i=> //; exists j.
Qed.

(** Source for [aer_packing_survival]: blueprint pk:new-paying.
    The union loses a fixed fraction at every step. *)
Theorem aer_packing_survival (mu : measure) (c : R) :
    is_measure mu -> (0 < c)%R ->
    (forall i, A i -> measure_measurable mu (Q i)) ->
    (forall i, A i -> mu (region (cross i)) <= c%:E * mu (Q i)) ->
    forall n, mu (region (gen n)) <= (c^+n)%:E * mu setT.
Proof.
move=> mm cp mq price.
have cn : 0 <= c%:E by rewrite lee_fin; exact (ltW cp).
elim=> [|n ih].
- by rewrite expr0 mul1e; apply: (measure_mono mm); move=> x _.
have step := @aer_packing_charge X J Q depth forest R mu mu c
  (gen n) (region (gen n.+1)) (fun i => region (cross i)) mm mm cp
  (fun i ai => mq i (@aer_packing_marked n i ai)) (@aer_packing_generation_cover n)
  (fun i fi => price i (@aer_packing_marked n i fi.1)).
apply: le_trans step _.
by rewrite exprS EFinM -muleA; exact (lee_wpmul2l cn ih).
Qed.
End PackingGeneration.
