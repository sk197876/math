(** OpenAI (2026), Lemma 2.5. Identify the selected count
    and propagate it through overlapping intermediate balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RegularMeasureContinuity ExtendedRealLimitBounds
  RegularMeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import CountGap CountSelection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountPropagation.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variable f : X -> R.
Local Notation err U q := (U `&` [set x | f x <> q%:R]).

(** Source for [aer_count_overlap]: blueprint lt:scalar.
    A point outside the two exceptional sets gives both counts.
    Outer measure suffices for the comparison. *)
Lemma aer_count_overlap (U V : set X) (p q : nat) :
  (mu (err U p) + mu (err V q) < mu (U `&` V))%E -> p = q.
Proof.
move=> more.
apply: contrapT=> ne.
have cover : U `&` V `<=` err U p `|` err V q.
  move=> x [ux vx].
  case: (pselect (f x = p%:R))=> fp; last by left; split.
  right; split=> // fq.
  by apply: ne; apply/eqP; rewrite -(@eqr_nat R) -fp -fq.
by move: more; rewrite ltNge (@measure_binary_cover R X mu mm _ _ _ cover).
Qed.

(** Source for [aer_count_chain]: blueprint lt:scalar and
    rem:lt-scalar-radii. Apply the overlap criterion between
    successive members of a finite chain. *)
Theorem aer_count_chain (U : nat -> set X) (q : nat -> nat) (n : nat) :
  (forall i, (i < n)%N ->
    (mu (err (U i) (q i)) + mu (err (U i.+1) (q i.+1))
      < mu (U i `&` U i.+1))%E) -> q 0%N = q n.
Proof.
elim: n=> // n ih adj.
have prev := ih (fun i lt => adj i (ltn_trans lt (ltnSn n))).
by rewrite prev; exact (aer_count_overlap (adj n (ltnSn n))).
Qed.

(** Source for [aer_count_majority]: blueprint lt:scalar.
    Compare the prescribed level set with the exceptional set
    of the selected count. *)
Lemma aer_count_majority (U : set X) (p q : nat) :
  (mu (err U p) < mu (U `&` [set x | f x = q%:R]))%E -> p = q.
Proof.
move=> more; apply: contrapT=> ne.
have sub : U `&` [set x | f x = q%:R] `<=` err U p.
  move=> x [ux fq]; split=> // fp.
  by apply: ne; apply/eqP; rewrite -(@eqr_nat R) -fp -fq.
by move: more; rewrite ltNge (measure_mono mm sub).
Qed.
End CountPropagation.
