(** Federer (1969), 4.1.28, pp. 385–386:
    after the previous tangent comparison puts all
    pointwise density terms on one unit line,
    integer multiplicities and summability leave only
    finitely many nonzero terms. Keep the norm
    abstract; no new exterior algebra or series
    construction is required for this supporting step. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal.
From Federer Require Import RealNormUP NonnegativeSum NonnegativeSumSupport VitaliNonmeasurableSet
  RealIntegerAbsoluteSeries.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [normed_integer_line_series_eventually_zero]:
    the finite pointwise integer-line sum behind
    the density eta in Federer 4.1.28,
    pp. 385–386. The common line and its
    unit generator are inputs only to this
    supporting algebraic implication; the original
    theorem must derive them from preceding tangents. *)
Theorem normed_integer_line_series_eventually_zero (R : realType)
    (V : lmodType R) (N : V -> R) (hN : is_real_seminorm N)
    (tau : V) (v : nat -> V) (a : nat -> R) :
  N tau = 1 ->
  (forall i, v i = (a i) *: tau) ->
  (forall i, @real_integers R (a i)) ->
  (nonnegative_sum setT (fun i => (N (v i))%:E) < +oo)%E ->
  exists K, forall i, (K <= i)%N -> v i = 0.
Proof.
move=> hUnit hLine hInteger hFinite.
have hNorm i : N (v i) = `|a i|.
  by rewrite (hLine i) (real_seminorm_scale hN) hUnit mulr1.
have hAbsolute : (nonnegative_sum setT (fun i => (`|a i|)%:E) < +oo)%E.
  have hSums : nonnegative_sum setT (fun i => (`|a i|)%:E) =
      nonnegative_sum setT (fun i => (N (v i))%:E).
    apply: nonnegative_sum_ext => i _; by rewrite hNorm.
  by rewrite hSums.
have [K hK] := real_integer_absolute_series_eventually_zero hInteger hAbsolute.
exists K => i hKi; by rewrite (hLine i) (hK i hKi) scale0r.
Qed.
