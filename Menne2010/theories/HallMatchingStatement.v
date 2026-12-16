(** Menne (2010), 2.14, pp. 377–378. If 0 < d < ∞, m ∈ N, S, T ∈ Q_Q(R^m),
    and for each subset X of spt S
      Σ_{x ∈ X} θ^0(S, x) + Σ_{y ∈ Y} θ^0(T, y) ≤ Q,
    where Y = (spt T) ∼ ⋃_{x ∈ X} B_d(x), then G(S, T) < Q^{1/2} d. Menne
    adds that, if S = Σ_i [[x_i]] and T = Σ_i [[y_i]], there is a
    permutation σ of {1, …, Q} with |x_i − y_{σ(i)}| < d for every i, by
    Hall's theorem on perfect matches. The statement is used in the proof
    of 3.15(1).
    Representation: Q_Q(R^m) is [menne_multiple_point_space] with the
    matching distance G of 2.1 as metric; θ^0(S, x) is the multiplicity
    [menne_multiplicity S x], and spt S is [menne_qpoint_support S]; the
    finite sums are [nonnegative_sum] over the sets in question; B_d(x) is
    the open ball [metric_open_ball x d]. Q ∈ N is taken positive, as in
    the definition of Q_Q(R^m) (2.1); for Q = 0 the conclusion would read
    0 < 0. Exact statement; no proof yet. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls CoveringFamilyUP NonnegativeSum.
From Menne2010 Require Import MultiplePoints MatchingMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HallMatching.
Variable R : realType.
Local Notation Y m := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation QQ m Q := (menne_multiple_point_space (Y m) Q).

(** Source for [menne_2_14_statement]: Menne (2010), 2.14, pp. 377–378.
    Exact statement. *)
Definition menne_2_14_statement : Prop :=
  forall (m Q : nat) (d : R) (S T : QQ m Q),
    (0 < m)%N -> (0 < Q)%N -> 0 < d ->
    (forall Xs : set (Y m), Xs `<=` menne_qpoint_support S ->
      (nonnegative_sum Xs (fun x => ((menne_multiplicity S x)%:R : R)%:E) +
       nonnegative_sum (menne_qpoint_support T `\` \bigcup_(x in Xs) metric_open_ball x d)
         (fun y => ((menne_multiplicity T y)%:R : R)%:E) <= (Q%:R : R)%:E)%E) ->
    mdist S T < Num.sqrt Q%:R * d.

End HallMatching.
