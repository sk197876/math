(** Federer (1969), 4.1.28, pp. 385–386:
    the actual summable terms on a common
    unit exterior line have finite nonzero
    support when their line coefficients are
    integers. Keep the supporting normed-space
    argument abstract and reuse the scalar
    finite-support result. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal.
From Federer Require Import RealNormUP NonnegativeSum NonnegativeSumSupport
  VitaliNonmeasurableSet RealIntegerAbsoluteSumFinite.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [normed_integer_line_sum_finite_support]:
    the finite pointwise line-sum step behind
    4.1.28, pp. 385–386. The geometric
    theorem must derive the common unit line
    from the original tangents before applying
    this supporting algebraic implication. *)
Theorem normed_integer_line_sum_finite_support (R : realType)
    (I : choiceType) (V : lmodType R) (N : V -> R)
    (hN : is_real_seminorm N) (C : set I) (tau : V)
    (v : I -> V) (a : I -> R) :
  N tau = 1 ->
  (forall i, C i -> v i = (a i) *: tau) ->
  (forall i, C i -> @real_integers R (a i)) ->
  (nonnegative_sum C (fun i => (N (v i))%:E) < +oo)%E ->
  finite_set (C `&` [set i | v i != 0]).
Proof.
move=> hUnit hLine hInteger hFinite.
have hNorm i : C i -> N (v i) = `|a i|.
  move=> hi; by rewrite (hLine i hi) (real_seminorm_scale hN) hUnit mulr1.
have hAbsolute : (nonnegative_sum C (fun i => (`|a i|)%:E) < +oo)%E.
  have hSums : nonnegative_sum C (fun i => (`|a i|)%:E) =
      nonnegative_sum C (fun i => (N (v i))%:E).
    apply: nonnegative_sum_ext => i hi; by rewrite hNorm.
  by rewrite hSums.
have hSupport := real_integer_absolute_sum_finite_support hInteger hAbsolute.
apply: (sub_finite_set _ hSupport) => i [hCi hNonzero].
split; first exact: hCi.
change (is_true (a i != 0)).
change (is_true (v i != 0)) in hNonzero.
apply/eqP => hZero; move: hNonzero.
by rewrite (hLine i hCi) hZero scale0r eqxx.
Qed.
