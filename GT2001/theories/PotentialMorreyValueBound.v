(** Gilbarg and Trudinger (2001), Theorems 7.17 and 7.26(ii).
    A bound for the oscillation controls each pointwise value
    by the mean magnitude and that oscillation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralComparison
  SummableRealFunctionUP SummableRealArithmetic FiniteMeasureBoundedNorm
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci RealTotalCharacteristicBounds.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MorreyValueBound.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable U : set X.
Variable f : X -> R.
Variables m C a : R.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma gt_7_26_oscillation_mean_value_bound :
  0 < m -> mu setT=m%:E -> measure_almost_everywhere mu U ->
  Int (fun y => `|f y|) a ->
  (forall x y, U x -> U y -> `|f x-f y| <= C) ->
  forall x, U x -> `|f x| <= a/m+C.
Proof.
move=> hm0 hmE hU hA hOsc x hx.
have hConstant b : Int (fun _ : X => b) (b * m).
  have h := @finite_measure_constant_integral R X mu hm m b hmE.
  apply: (measure_integral_graph_equivalent _ h)=> y z.
  by rewrite real_total_integrand_graph.
have hRight := @real_total_integral_add R X mu hm _ _ _ _ hA (hConstant C).
have hBound : measure_almost_everywhere mu
    (partial_extended_le_locus (real_total_integrand (fun _ => `|f x|))
      (real_total_integrand (fun y => `|f y|+C))).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hU)=> y hy.
  exists (`|f x|)%:E,(`|f y|+C)%:E; split.
  - by rewrite real_total_integrand_graph.
  split; first by rewrite real_total_integrand_graph.
  rewrite lee_fin.
  have h := ler_normD (f x-f y) (f y).
  rewrite subrK in h.
  apply: le_trans h _.
  have hD := lerD (hOsc x y hx hy) (lexx `|f y|).
  by rewrite [C+`|f y|]addrC in hD.
have h := @measure_integral_monotone R X mu hm _ _ _ _ (hConstant `|f x|) hRight hBound.
rewrite lee_fin in h.
rewrite -(ler_pM2r hm0) mulrDl divfK ?gt_eqF //.
Qed.
End MorreyValueBound.
