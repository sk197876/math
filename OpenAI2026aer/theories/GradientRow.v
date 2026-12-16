(** OpenAI (2026), Lemma 2.5. Coefficient measures for
    one component of the gradient equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls HilbertFormCompactness
  TensorUP Hom FiniteCoordinates RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLinear NormDifferentialArithmetic NormClassOneUP NormRegularity
  NormDifferentialDirectional NormPartialDerivative NormRegularityOperations.
From CalderonZygmund1952 Require Import CompactPartial PartialProducts.
From Federer Require Import CompactFunctionSpaceUP CompactFunctionSpace CompactFunctionSpaceLaws
  CompactSupportFunctionUP EuclideanClosedBallCompact RealMetricBackground
  NormClassZeroTopology ScalarSignBorel EuclideanDistributionMeasureContext.
From OpenAI2026aer Require Import TestPartials TestTuple PotentialMeasure PotentialSigned
  PotentialProfile PotentialGradient TestMeasures TestAction GradientGraph.
From Federer Require Import PartialLinearMap.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientRow.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation V := (R_n R m).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation e := (@coordinate_basis R m).
Local Notation smooth := (norm_class_all_orders hN hR (fun _ => True)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).
Local Notation cont f := (@norm_class_zero R V R^o N abs (fun _ => True) f).

Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation C := (compact_function_space R X).
Local Notation ev := (@compact_function_evaluate R X).
Local Notation ce := (@compact_function_space_specification R X).
Local Notation T := (GRing.Lmodule.clone R ('I_m.+1 -> C) _).
Local Notation fun0 u := (ev (u ord0)).
Local Notation der u i := (ev (u (lift ord0 i))).
Local Notation signed := (aer_signed_measure R m).
Local Notation act := (@aer_act R m).
Local Notation sizev := (@aer_signed_mass R m).
Variable v : signed.
Variable j : 'I_m.

(** Source for [aer_gradient_inequality]: blueprint lt:scalar
    and eq:lt:gradient-equation. It suffices to bound the action
    on a derivative by the common bound for the test and its
    first partial derivatives. *)
Definition aer_gradient_inequality (E : R) :=
  forall (i : 'I_m) (f : V -> R) (u : 'I_m -> V -> R) (s H : R),
    s < 4 -> aer_bounded_test f u s H -> `|act v (u i)| <= E*H.

Variable E : R.
Hypothesis bd : aer_gradient_inequality E.
Local Notation graph := (aer_gradient_graph v j).

(** Source for [aer_gradient_graph_bound]: blueprint lt:scalar.
    A bound for the tuple bounds the linear functional on
    its graph with the same constant. *)
Lemma aer_gradient_graph_bound (w : T) (z : R^o) (H : R) :
  graph w z -> 0 <= H -> (forall i x, `|ev (w i) x| <= H) -> z <= E*H.
Proof.
move=> [[s [s4 sf off du]] ->] hn high.
apply: (le_trans (ler_norm _)).
apply: (@bd j (fun0 w) (fun i => der w i) s H s4).
constructor=> //.
- by move=> i; exact (aer_partial_support sf off (du i)).1.
- by move=> i; exact (aer_partial_support sf off (du i)).2.
Qed.

(** Source for [aer_gradient_row]: blueprint eq:lt:gradient-equation.
    Retain the coefficient of the undifferentiated test in
    the first position until the sign change in the equation. *)
Theorem aer_gradient_row :
  0 <= E ->
  exists P : 'I_m.+1 -> signed, (forall i, sizev (P i) <= 2*E) /\
    forall (f : V -> R) (u : 'I_m -> V -> R) (s : R),
      smooth f -> s < 4 -> cz_supported s f -> (forall i, cz_partial i f (u i)) ->
      act v (u j) = act (P ord0) f + \sum_i act (P (lift ord0 i)) (u i).
Proof.
move=> en.
have repr := @aer_test_measures R m [the finType of 'I_m.+1] graph E en
  (aer_gradient_graph_linear v j) aer_gradient_graph_bound.
destruct repr as [P [cost agree]].
exists P; split=> // f u s sf s4 off du.
have [w [wf wu]] := aer_test_tuple sf off du.
have gw : graph w (act v (u j)).
  split; last by rewrite wu.
  exists s; rewrite wf; split=> //.
  by move=> i; rewrite wu.
rewrite (agree w _ gw) big_ord_recl wf.
congr (_ + _); by apply: eq_bigr=> i _; rewrite wu.
Qed.
End GradientRow.
