(** Allard (1972), proof of 3.5(3), pp. 432–433.
    For a nonnegative series of rectifiable carriers,
    summing the weighted carrier counts on a fibre
    gives the sum of the series multiplicities at the
    points of that fibre. This is the regrouping of
    the two sums in the projected mass formula. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal.
From Federer Require Import CountingMeasure NonnegativeSum NonnegativeSumProduct
  NonnegativeSumScale NonnegativeSumRestriction NonnegativeSumSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section LinearFibreMultiplicity.
Variables (R : realType) (X : choiceType) (Y : Type).
Variables (f : X -> Y) (E : nat -> set X) (c : nat -> R).
Local Notation F y := [set x : X | f x = y].

Theorem allard_fibre_series_multiplicity y :
  (forall i, (0 <= c i)%R) ->
  nonnegative_sum [set: nat] (fun i => (c i)%:E * counting_measure (F y `&` E i)) =
  nonnegative_sum (F y) (fun x => nonnegative_sum [set: nat]
    (fun i => if x \in E i then (c i)%:E else 0)).
Proof.
move=> c0.
pose a (p : nat * X) := if p.2 \in E p.1 then (c p.1)%:E else 0.
have a0 p : ([set: nat] `*` F y) p -> 0 <= a p.
  move=> _; rewrite /a; case: ifP=> _.
  - by rewrite lee_fin c0.
  - exact: lexx.
rewrite -(@nonnegative_sum_product_second R nat X [set: nat] (F y) a a0).
rewrite (@nonnegative_sum_product_first R nat X [set: nat] (F y) a a0).
apply: nonnegative_sum_ext=> i _.
rewrite /a /= nonnegative_sum_restrict counting_measure_sum.
rewrite -(@nonnegative_sum_scale R X (F y `&` E i) (fun _ => 1%:E) (c i) (c0 i)).
- by apply: nonnegative_sum_ext=> x _; rewrite mule1.
- by move=> x _; rewrite lee_fin ler01.
Qed.

End LinearFibreMultiplicity.
