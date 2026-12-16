(** OpenAI (2026), Lemma 2.7. Borel sets for the successive
    binary digits of a spatial weight. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import GeometricPowerBounds NonnegativeSum NonnegativeSumSupport
  NonnegativeSumNatPrefix NonnegativeSumContinuity ExtendedRealLimitBounds.
From Federer Require Import RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFamilyBasic TopologicalBorel.
From OpenAI2026aer Require Import BinaryRemainder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports.

Section BinarySets.
Variables (R : realType) (X : topologicalType).
Local Notation line := (real_line_metric R).
Variable w : X -> line.
Hypothesis bw : is_borel_function w.
Local Notation delta j := (aer_binary_step R j).
Local Notation r x j := (aer_binary_remainder (w x) j).

(** Source for [aer_remainder_borel]: blueprint lt:config.
    Express the next superlevel set by two superlevel sets
    of the preceding remainder and its digit set. *)
Lemma aer_remainder_borel j t :
  borel_set [set x | t <= r x j].
Proof.
elim: j t=> [|j ih] t.
- have cl : closed [set z : line | t <= (z : R)].
    have eq : [set z : line | t <= (z : R)] = ~` [set z : line | (z : R) < t].
      by apply: funext=> z; apply: propext; rewrite /= leNgt; split=> /negP.
    by rewrite eq; apply: open_closedC; exact (@open_lt R t).
  exact (borel_function_preimage bw (closed_borel_set cl)).
pose A s := [set x | s <= r x j].
have eq : [set x | t <= r x j.+1] =
    (A (delta j) `&` A (t+delta j)) `|` (A t `\` A (delta j)).
  apply: funext=> x; apply: propext; rewrite /A /=.
  case: (leP (delta j) (r x j))=> dx.
  - rewrite lerBrDl addrC; split=> [good|[[ _ good]|[_ bad]]] //.
    + by left; split.
  split=> [good|[[bad _]|[good _]]] //; by right; split.
rewrite eq.
apply: (borel_family_binary_union (borel_sets_family X)).
- exact (borel_family_binary_intersection (borel_sets_family X) (ih _) (ih _)).
exact (borel_set_difference (ih _) (ih _)).
Qed.

(** Source for [aer_binary_sets]: blueprint lt:config.
    Use the same nonnegative coefficients at every point
    of the source. *)
Theorem aer_binary_sets :
  (forall x, 0 <= w x <= 1) ->
  exists C : nat -> set X, (forall j, borel_set (C j)) /\
    forall x, nonnegative_sum [set: nat]
      (fun j => if x \in C j then (delta j)%:E else 0%E) = (w x)%:E.
Proof.
move=> unit.
exists (fun j => [set x | delta j <= r x j]); split; first exact: (fun j => aer_remainder_borel j _).
move=> x; rewrite -(aer_binary_series (unit x)).
apply: nonnegative_sum_ext=> j _.
have eq : (x \in [set y | delta j <= r y j]) = (delta j <= r x j).
  by apply/idP/idP=> h; [exact: set_mem h|exact: mem_set h].
by rewrite eq.
Qed.
End BinarySets.
