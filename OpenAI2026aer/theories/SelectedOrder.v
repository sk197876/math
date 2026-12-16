(** OpenAI (2026), Lemma 2.7. Consequence of the scalar
    selection for exceptional subsets of the inner ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP FiniteSignedRealIntegral MeasureIntegralUniqueness
  RealIntegralFunctionalUP RealIntegralFunctional RadonCompactScalarIntegral
  FunctionLatticeUP CompactSupportFunctionUP CompactSupportFunctionLattice
  VectorFunctionLattice CompactUniformNorm DaniellIntegralUP DaniellVariationUP
  DaniellVariation DaniellVariationFunctionals CompactDaniellTotalVariation
  CompactSupportRadonRepresentation VectorVariationSupremum ExtendedRealBoundsUP
  CompactOpenContentUP RadonPositiveCompactOpenContent RadonPositiveCompactUniqueness.
From Federer Require Import CompactSupportRieszRepresentation
  FunctionLatticeSeminormUP MonotoneDaniellIntegralUP DaniellIntegralNegation
  DaniellIntegralAlgebra DaniellSpaceCompactness.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerNorm InnerMetric MeasureBinaryAddition MeasureScaleIntegral
  RadonPositiveCompactComparison SubgraphRadonMeasureSum.
From OpenAI2026aer Require Import TotalVariation MassVariation ScalarScale ProjectedOrder ScalarSelection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SelectedOrder.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hA).
Local Notation K := (@compactly_supported_continuous_functions R X).
Local Notation pos := (positive_function_lattice K).
Local Notation int mu f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Variables (nu mu : set X -> \bar R).
Hypotheses (mn : is_measure nu) (rn : is_radon_measure nu)
  (mm : is_measure mu) (rm : is_radon_measure mu).
Variables (a : R_n R m -> R) (count : X -> \bar R).
Variables (A delta d B J w : R) (q : nat).
Local Notation U := [set x : X | inner_norm hA x < 1].
Local Notation err := ((J+A*((8+4*q%:R)*B))*d).
Hypotheses (qp : (0 < q)%N) (fin : (mu setT < +oo)%E)
  (sel : aer_ball_selection a mn rn mm rm count A delta d B J w q).

(** Source for [aer_selected_order]: blueprint lt:config,
    all support points. The bound for the variation on
    the entire inner ball suffices on every subset. *)
Theorem aer_selected_order (Z : set X) :
  Z `<=` U ->
  (nu Z <= (q%:R : R)%:E * mu Z + err%:E)%E /\
  ((q%:R : R)%:E * mu Z <= nu Z + err%:E)%E.
Proof.
move=> sub.
have [rho tv] := aer_ball_variation sel.
have high := aer_ball_mass sel tv.
have small : (rho Z <= err%:E)%E.
  apply: (le_trans _ high).
  apply: (le_trans (measure_mono (aer_total_measure tv) sub)).
  by rewrite -{1}(adde0 (rho U)); apply: leeD (lexx _) (measure_nonnegative mm _).
have posq : 0 < (q%:R:R) by rewrite ltr0n.
split.
- exact (le_trans (aer_projected_order tv posq fin Z) (leeD (lexx _) small)).
exact (le_trans (aer_reference_order tv posq fin Z) (leeD (lexx _) small)).
Qed.
End SelectedOrder.
