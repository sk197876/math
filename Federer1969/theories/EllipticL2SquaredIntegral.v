(** Federer (1969), 5.2.1, p. 532. The squared (L^2) norm
    gives the integral of the squared pointwise Hilbert norm. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals
  constructive_ereal topology.
From Federer Require Import InnerProductUP InnerNorm InnerMetric HilbertFormCompactness
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition
  PartialNormPower MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralBounds MeasureNonnegativeLowerIntegral MeasureIntegralUniqueness
  SummableRealFunctionUP MeasureUP MeasurableFunctionUP MeasureLpNorm
  ExtendedPositivePower ExtendedPositivePowerIterate EllipticL2
  RealPower RealPowerNaturalHausdorff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

(** Source for [elliptic_l2_squared_integral]: Federer 5.2.1, p. 532.
    The sealed finite-exponent norm of 2.4.12 determines the integral
    of (|f|^2) with its actual partial domain. *)
Theorem elliptic_l2_squared_integral (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (V : lmodType R)
    (B : V -> V -> R) (hB : is_inner_product B)
    (f : partial_function X (inner_metric_space hB)) :
  is_measure mu -> is_measure_measurable_function mu f ->
  is_measure_integral mu (partial_norm_power (inner_norm hB) 2%R f)
    (extended_positive_power (elliptic_l2_norm mu f) 2%R).
Proof.
move=> hm hf.
have hP : (1 <= 2 :> R)%R by rewrite ler1n.
have [_ [a [ha hEq]]] := @measure_lp_norm_specification R X V (inner_norm hB)
  (inner_norm_real_norm hB) mu 2%R f hm hP (elliptic_inner_norm_measurable hm hf).
have hPos : (0 < 2 :> R)%R by rewrite ltr0n.
have hInvPos : (0 < (2 : R)^-1)%R by rewrite invr_gt0.
have hAE := @partial_norm_power_almost_nonnegative R X V mu hm (inner_norm hB)
  2%R f (measurable_function_domain hf).
have ha0 : 0 <= a.
  have he := measure_lower_integral_unique (measure_lower_integral_specification _ _) ha.2.2.
  rewrite -he.
  exact: (@measure_lower_integral_nonnegative R X mu hm _ hAE).
rewrite /elliptic_l2_norm hEq (extended_positive_power_iterate ha0 hInvPos hPos).
by rewrite mulVf ?gt_eqF // extended_positive_power_one.
Qed.

(** Source for [elliptic_total_l2_squared_integral]: Federer 5.2.1,
    p. 532. A total representative has the same squared-norm
    integral, in ordinary real powers. *)
Corollary elliptic_total_l2_squared_integral (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (V : lmodType R)
    (B : V -> V -> R) (hB : is_inner_product B)
    (f : X -> inner_metric_space hB) :
  is_measure mu -> is_measure_measurable_function mu (partial_function_total f) ->
  is_measure_integral mu (real_total_integrand (fun x => (inner_norm hB (f x)^+2)%R))
    (extended_positive_power (elliptic_l2_norm mu (partial_function_total f)) 2%R).
Proof.
move=> hm hf.
apply: (@measure_integral_graph_equivalent R X mu _ _ _ _
  (elliptic_l2_squared_integral hm hf))=> x a.
rewrite real_total_integrand_graph.
split.
- move=> [v [hv <-]]; change (f x=v) in hv.
  by rewrite -hv (real_power_natural_exponent 2%N (inner_norm_nonnegative hB (f x))).
- move=> <-; exists (f x); split; first by [].
  by rewrite (real_power_natural_exponent 2%N (inner_norm_nonnegative hB (f x))).
Qed.
