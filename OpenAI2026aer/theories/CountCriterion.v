(** OpenAI (2026), Lemma 2.5. The volume threshold and the
    two criteria for agreement with a prescribed integer. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RegularMeasureContinuity ExtendedRealLimitBounds
  RegularMeasureUP MeasureSplit MeasureAlmostUP MeasureAlmostBasic.
From OpenAI2026aer Require Import CountGap CountSelection CountPropagation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CountCriterion.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variable U : set X.
Variable f : X -> R.
Variables (W B c : R).
Local Notation err q := (U `&` [set x | f x <> q%:R]).
Local Notation bad t := (U `&` [set x | t < `|f x-c|]).
Hypotheses (volume : mu U = W%:E) (bn : 0 <= B) (small : 16*B < W)
  (natural : measure_almost_everywhere mu
    [set x | U x -> exists j : nat, f x = j%:R])
  (weak : forall t : R, 0 < t -> (mu (bad t) <= (B/t)%:E)%E).

(** Source for [aer_count_small]: blueprint lt:scalar.
    A lower bound for the reference volume suffices in the
    smallness condition. *)
Lemma aer_count_small (d W0 : R) :
  0 < d -> d < 1/2 -> 0 < W0 -> W0 <= W -> 16*B <= d * W0 ->
  16*B < W /\ 2*B <= d * W.
Proof.
move=> dp dh wp low bd.
have wide := le_trans bd (ler_wpM2l (ltW dp) low).
split.
- have one : d < 1 by lra.
  apply: (le_lt_trans wide).
  by rewrite -{2}(mul1r W) ltr_pM2r //; exact (lt_le_trans wp low).
by apply: (le_trans _ wide); apply: (ler_wpM2r bn); rewrite ler_nat.
Qed.

(** Source for [aer_count_criterion]: blueprint lt:scalar.
    The constants in the exceptional volume and the centre
    error are independent of the prescribed relative volume. *)
Theorem aer_count_criterion (d : R) :
  2*B <= d*W ->
  exists q : nat,
    [ /\ `|q%:R-c|*W <= 4*B,
      (mu (err q) <= (2*B)%:E)%E,
      (mu (err q) <= (d*W)%:E)%E,
      (forall Q : nat, ((W/2)%:E < mu (U `&` [set x | f x = Q%:R]))%E -> q = Q) &
      (forall (Q : nat) (b : R), `|b-c| <= 1/4 -> `|b-Q%:R| <= 1/4 -> q = Q) ].
Proof.
move=> bd.
have [q [qc dist ex]] := aer_count_selection mm volume bn small natural weak.
exists q; split=> //.
- by apply: (le_trans ex); rewrite lee_fin.
- move=> Q maj; apply: (aer_count_majority mm).
  apply: (le_lt_trans ex); apply: (lt_trans _ maj); rewrite lte_fin.
  by move: bn small; lra.
move=> Q b near hit; exact (aer_count_by_average qc near hit).
Qed.
End CountCriterion.
