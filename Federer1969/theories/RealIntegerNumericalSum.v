(** Federer (1969), 4.1.28, pp. 385–386:
    the summable integer coefficients on a common
    tangent line have an integer sum. Reuse
    the original arbitrary numerical sum of 2.1.1,
    pp. 52–53, and the proved additive subgroup
    of real integers. No enumeration defines the sum. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality reals constructive_ereal.
From Federer Require Import TopologicalGroupUP VitaliNonmeasurableSet
  NonnegativeSum NumericalSum RealIntegerAbsoluteSumFinite NumericalSumFiniteSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [real_integer_finite_sum]: finite
    integer sums in the density argument of
    4.1.28, pp. 385–386. This is the
    finite-sum case of 2.1.1(1), p. 52,
    using the previously proved subgroup laws. *)
Lemma real_integer_finite_sum (R : realType) (I : choiceType)
    (F : {fset I}) (a : I -> R) :
  (forall i, i \in F -> @real_integers R (a i)) ->
  @real_integers R (\sum_(i <- F) a i).
Proof.
move=> hInteger; rewrite big_seq; apply: big_ind.
- exact: (subgroup_unit (@real_integers_subgroup R)).
- move=> x y; exact: (subgroup_mul (@real_integers_subgroup R)).
- exact: hInteger.
Qed.

(** Source for [real_integer_absolute_numerical_sum]:
    the actual pointwise integer coefficient of
    the sum eta in 4.1.28, pp. 385–386.
    Absolute summability is the conclusion supplied
    by the preceding integral argument. The
    original index set may be uncountable. *)
Theorem real_integer_absolute_numerical_sum (R : realType)
    (I : choiceType) (C : set I) (a : I -> R) :
  (forall i, C i -> @real_integers R (a i)) ->
  (nonnegative_sum C (fun i => (`|a i|)%:E) < +oo)%E ->
  exists b : R, @real_integers R b /\
    numerical_sum C (fun i => (a i)%:E) = Some b%:E.
Proof.
move=> hInteger hFinite.
pose Active := C `&` [set i | a i != 0].
have hActive : finite_set Active :=
  real_integer_absolute_sum_finite_support hInteger hFinite.
pose F := fset_set Active.
have hContained i : i \in F -> C i.
  rewrite /F in_fset_set //; by move/set_mem=> [hi _].
have hOff i : C i -> i \notin F -> a i = 0.
  move=> hi hNot; have [hZero | hNonzero] := eqVneq (a i) 0.
    exact: hZero.
  have hMember : i \in F.
    rewrite /F in_fset_set //; apply/mem_set; by split.
  by exfalso; move: hNot; rewrite hMember.
exists (\sum_(i <- F) a i); split.
- apply: real_integer_finite_sum => i hi.
  exact: hInteger i (hContained i hi).
- exact: (@numerical_sum_real_finite_support R I C F a hContained hOff).
Qed.

(** Source for [real_integer_nonzero_absolute_nat]: the
    nonzero integer coefficient has positive integer
    length, supporting condition (4) of 4.1.28,
    p. 385. The zero coefficient is
    removed from the final carrier, as in
    the original proof on p. 386. *)
Lemma real_integer_nonzero_absolute_nat (R : realType) (b : R) :
  @real_integers R b -> b != 0 ->
  exists q : nat, (0 < q)%N /\ `|b| = q%:R.
Proof.
move=> [k ->] hNonzero.
exists (absz k); split.
- rewrite absz_gt0; apply/eqP => hZero.
  by move: hNonzero; rewrite hZero mulr0z eqxx.
- by rewrite -intr_norm -natr_absz.
Qed.
