(** Federer (1969), 5.2.4, p. 538, integration of the Taylor bound
    with respect to the base point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals
  constructive_ereal classical_sets.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison MeasureIntegralAddition
  MeasureIntegralGraphEquivalence PartialExtendedOrderLoci
  FiniteMeasureBoundedNorm FiniteSignedRealIntegral RealMetricBackground
  SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [sobolev_integrate_taylor_majorants]: supporting step for
    the first display in Federer 5.2.4, p. 538. Integrating the
    pointwise Taylor estimate over the ball multiplies the left
    side by the ball volume. The polynomial terms and scalar
    remainder majorant retain their own integral values. *)
Lemma sobolev_integrate_taylor_majorants (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) k
    (M v c : R) (C : 'I_k -> R)
    (P : 'I_k -> X -> R) (rem : X -> R) :
  mu setT = M%:E ->
  (forall i, is_measure_integral mu (real_total_integrand (P i)) (C i)%:E) ->
  is_measure_integral mu (real_total_integrand rem) c%:E ->
  measure_almost_everywhere mu [set x | v <= (\sum_(i < k) P i x) + rem x] ->
  M*v <= (\sum_(i < k) C i) + c.
Proof.
move=> hMass hP hRem hv.
have hSum := @finite_signed_real_sum_integral R X [the eqType of 'I_k]
  mu hm (index_enum 'I_k) P C (fun i _ => hP i).
have hWhole := @real_total_integral_add R X mu hm _ _ _ _ hSum hRem.
have hL := @finite_measure_constant_integral R X mu hm M v hMass.
have hI : is_measure_integral mu (real_total_integrand (fun _ => v)) (M*v)%:E.
  rewrite mulrC; apply: (measure_integral_graph_equivalent _ hL)=> x z.
  by rewrite real_total_integrand_graph.
have hLe : measure_almost_everywhere mu
    (partial_extended_le_locus (real_total_integrand (fun _ => v))
      (real_total_integrand (fun x => (\sum_(i < k) P i x) + rem x))).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hv)=> x hx.
  exists v%:E,((\sum_(i < k) P i x) + rem x)%:E.
  by rewrite !real_total_integrand_graph lee_fin; split=> //; split.
have hComp := @measure_integral_monotone R X mu hm _ _ _ _ hI hWhole hLe.
by rewrite lee_fin in hComp.
Qed.
