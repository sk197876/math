(** Giusti (2003), section 10.2, equation (10.25).
    A bounded quadratic error supported in a fixed compact
    set and eventually zero at every interior point has
    vanishing mean square by bounded convergence. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness SummableRealFunctionUP
  MeasurableFunctionUP PartialFunctionUP PartialAbsolutePartsGraph PartialExtendedOrderLoci
  PartialDominatedConvergence MeasureBoundedConvergence ExtendedRealOrderLimit
  LatticeL1ApproximationLaws.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryThinStripLimit.
Variables (R : realType) (E : choiceType).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable f : nat -> E -> R.
Variable B : E -> R.
Local Notation F j := (real_total_integrand (f j)).
Local Notation G := (real_total_integrand (fun _ : E => (0:R))).
Local Notation H := (real_total_integrand B).

Theorem giusti_10_25_bounded_eventually_vanishing_moments :
  is_measure_summable mu H ->
  (forall j, is_measure_measurable_function mu (F j)) ->
  (forall j x, `|f j x| <= B x) ->
  measure_almost_everywhere mu [set x | exists J : nat, forall j, (J<=j)%N -> f j x=0] ->
  exists a : nat -> R, (forall j, is_measure_integral mu (F j) (a j)%:E) /\
    extended_order_limit (fun j => (a j)%:E) 0.
Proof.
move=> hB hF hDom hEv.
have hG := @real_total_zero_integral R E mu hm.
have hDom' j : measure_almost_everywhere mu
    (partial_extended_le_locus (partial_extended_function_absolute_value (F j)) H).
  apply: (@measure_almost_everywhere_mono R E mu hm setT _ _ (measure_almost_everywhere_true hm))=> x _.
  exists (`|f j x|)%:E,(B x)%:E; split.
  - exists (f j x)%:E; by rewrite real_total_integrand_graph abse_EFin.
  by rewrite real_total_integrand_graph lee_fin; split=> //; exact: hDom.
have hLim : measure_almost_everywhere mu (partial_extended_convergence_locus (fun j => F j) G).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hEv)=> x [J hJ].
  exists (fun j => (f j x)%:E),0%E; split; first by move=> j; rewrite real_total_integrand_graph.
  split; first by rewrite real_total_integrand_graph.
  split=> z hz; exists J=> j hj; by rewrite (hJ j hj).
have [a [e [b [ha [hb [_ [_ hl]]]]]]] :=
  @measure_bounded_convergence R E mu hm (fun j => F j) G H hB hF hG.1 hDom' hLim.
have eb := @measure_integral_unique R E mu G b%:E 0%E hb hG.
by exists a; split=> //; rewrite eb in hl.
Qed.
End BoundaryThinStripLimit.
