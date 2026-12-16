(** Calderón–Zygmund (1952), Chapter I. Comparison with the
    values of the kernel at the centres of the stopping balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import RealMetricBackground MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic FiniteSignedRealIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureCharacteristicIntegral.

From Federer Require Import StieltjesDistributionFunction.
From CalderonZygmund1952 Require Import CellIntegrals.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedCancellation.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation laws := (@CharacteristicFunction.laws R X).
Variable I : finType.

(** Source for [cz_integral_bound]: blueprint lem:cancel,
    eq:cancel:pointwise. Compare both signs of a signed
    integral with the same majorant. *)
Lemma cz_integral_bound (F G : X -> R) (u b : R) :
  int F u -> int G b -> (forall x, `|F x| <= G x) -> `|u| <= b.
Proof.
move=> fi gi dom.
rewrite ler_norml; apply/andP; split.
- rewrite -lerNl -mulN1r.
  apply: (real_total_integral_le mm (@real_total_integral_scale R X mu mm _ _ (-1) fi) gi)=> x.
  have hx := dom x; rewrite ler_norml in hx.
  by rewrite mulN1r lerNl; exact: (andP hx).1.
apply: (real_total_integral_le mm fi gi)=> x.
by have hx := dom x; rewrite ler_norml in hx; exact: (andP hx).2.
Qed.

Variables (F : I -> X -> R) (w : I -> R).
Hypothesis fi : forall i, int (F i) (w i).

(** Source for [cz_weighted_integral]: blueprint lem:split,
    eq:split:mean. The coefficient may have either sign. *)
Lemma cz_weighted_integral (c : I -> R) :
  int (fun x => \sum_i c i * F i x) (\sum_i c i*w i).
Proof.
apply: (@cz_sum_integral R X mu mm I (fun i x => c i * F i x) _)=> i.
exact (@real_total_integral_scale R X mu mm _ _ (c i) (fi i)).
Qed.

(** Source for [cz_weighted_cancellation]: blueprint lem:cancel,
    eq:cancel:difference to eq:cancel:pointwise. Apply the same
    comparison to the original and the replacement measures.
    Their weighted sums at the centres will agree. *)
Theorem cz_weighted_cancellation (k : X -> R) (c e : I -> R) (u : R) :
  (forall i x, 0 <= F i x) ->
  (forall i x, F i x != 0 -> `|k x-c i| <= e i) ->
  int (fun x => k x * (\sum_i F i x)) u ->
  `|u-(\sum_i c i*w i)| <= \sum_i e i*w i.
Proof.
move=> nn osc ki.
apply: (cz_integral_bound (real_total_integral_subtract mm ki (cz_weighted_integral c))
  (cz_weighted_integral e))=> x.
rewrite big_distrr /= -sumrB.
apply: (le_trans (ler_norm_sum _ _ _)); apply: ler_sum=> i _.
rewrite -mulrBl normrM (ger0_norm (nn i x)).
case: (eqVneq (F i x) 0)=> [->|ne]; first by rewrite !mulr0.
exact (ler_wpM2r (nn i x) (osc i x ne)).
Qed.

End WeightedCancellation.
