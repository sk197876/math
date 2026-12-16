(** OpenAI (2026), Lemma 6.3. The mass lost at one step. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction
  MeasureCountableClosure.
From OpenAI2026aer Require Import PackingForest PackingGeneration.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PackingPayment.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Hypothesis forest : aer_packing_forest Q depth.
Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation fstQ := (@aer_packing_first X J Q depth).
Local Notation region A := (\bigcup_(i in A) Q i).
Local Open Scope ereal_scope.
Variables (A : set J) (d : J -> R) (L : R).

Local Notation cross := (@aer_packing_crossing X J Q R A d L).

(** Source for [aer_packing_payment]: blueprint eq:pk:pack:payment.
    The set of controlled density may be any subset of the
    cube on which no marked descendant crosses the threshold. *)
Definition aer_packing_payment (mu : measure) (z : R) :=
  forall i, A i -> exists H : set X,
    [ /\ H `<=` Q i, z%:E * mu (Q i) <= mu H &
      forall j, A j -> Q j `<=` Q i ->
        forall x, H x -> Q j x -> (d j <= L* d i)%R ].

(** Source for [aer_packing_payment_bound]: blueprint
    eq:pk:pack:payment. Split off the measurable union of
    the crossing cubes before comparing the two masses. *)
Lemma aer_packing_payment_bound (mu : measure) (z : R) :
    is_measure mu -> (forall i, A i -> measure_measurable mu (Q i)) ->
    aer_packing_payment mu z ->
    forall i, A i -> forall w : R, mu (Q i) = w%:E ->
    mu (region (cross i)) <= (1-z)%:E * mu (Q i).
Proof.
move=> mm mq pay i ai w mass.
have [H [inside big safe]] := pay i ai.
pose U := region (cross i).
have sub : U `<=` Q i by move=> x [j [_ sj _] qj]; exact (sj x qj).
have avoid : H `<=` Q i `\` U.
  move=> x hx; split; first exact (inside x hx).
  move=> [j [aj sj high] qj].
  by move: high; rewrite ltNge (safe j aj sj x hx qj).
have equal : Q i `&` U = U.
  by apply/seteqP; split=> [x [_ ux] //|x ux]; split=> //; exact (sub x ux).
have split0 := @measure_measurable_countable_union R X J mu mm (cross i)
  Q (ltac:(exact: countableP)) (fun j step => mq j (ltac:(by case: step))) (Q i).
change (mu (Q i) = mu (Q i `&` U)+mu (Q i `\` U)) in split0.
rewrite equal in split0.
have bound := leeD2l (mu U) (le_trans big (measure_mono mm avoid)).
rewrite -split0 mass -EFinM in bound.
have eqn : w = ((1-z)* w+z* w)%R by ring.
rewrite {2}eqn EFinD leeD2rE // in bound.
by rewrite mass -EFinM.
Qed.
End PackingPayment.
