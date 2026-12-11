(** Federer (1969), 5.2.6, p. 541. Uniform bounds
    on the derivative fields also give uniform square
    norms on a ball of finite measure. *)
From mathcomp Require Import all_boot all_order all_algebra reals classical_sets constructive_ereal.
From Federer Require Import InnerProductUP InnerNorm InnerMetric MeasureUP MeasureRestriction MeasureRestrictionSupport
  MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralComparison MeasureIntegralGraphEquivalence FiniteMeasureBoundedNorm
  SummableRealFunctionUP PartialFunctionBasic ExtendedPositivePower ExtendedPositivePowerOrder
  RealPowerNaturalHausdorff EllipticL2 EllipticL2SquaredIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_pointwise_bound_finite_l2]:
    the uniform local L² bounds in the last paragraph
    of Federer 5.2.6, p. 541. On a finite-measure set,
    the constant derivative bound from 5.2.5 dominates
    the squared integral by 2.4.4(5), p. 82. *)
Lemma elliptic_pointwise_bound_finite_l2 (R : realType) (X : choiceType)
    (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B)
    (mu : set X -> \bar R) (hm : is_measure mu) (S : set X)
    (f : X -> inner_metric_space hB) (C mass : R) :
  0 <= C -> 0 <= mass -> mu S = mass%:E ->
  is_measure_measurable_function (measure_restrict mu S) (partial_function_total f) ->
  (forall x, S x -> inner_norm hB (f x) <= C) ->
  (elliptic_l2_norm (measure_restrict mu S) (partial_function_total f) <=
    (C * Num.sqrt mass)%:E)%E.
Proof.
move=> hC hMass0 hMass hF hBound.
pose nu := measure_restrict mu S.
have hn := measure_restrict_is_measure hm S.
pose L := elliptic_l2_norm nu (partial_function_total f).
have hL0 := elliptic_l2_norm_nonnegative hn hF.
have hInt := @elliptic_total_l2_squared_integral R X nu V B hB f hn hF.
have hN : nu setT = mass%:E by rewrite /nu /measure_restrict setIT.
have hConstTotal := @finite_measure_constant_integral R X nu hn mass (C^+2) hN.
have hConst : is_measure_integral nu (real_total_integrand (fun _ => C^+2)) (C^+2*mass)%:E.
  apply: (@measure_integral_graph_equivalent R X nu _ _ _ _ hConstTotal)=> x a.
  by rewrite real_total_integrand_graph.
have hS : measure_almost_everywhere nu S :=
  @measure_restrict_outside_null R X mu hm S (~` S) (fun x hx => hx).
have hDom : measure_almost_everywhere nu
    (partial_extended_le_locus (real_total_integrand (fun x => (inner_norm hB (f x))^+2))
      (real_total_integrand (fun _ => C^+2))).
  apply: (@measure_almost_everywhere_mono R X nu hn _ _ _ hS)=> x hx.
  exists ((inner_norm hB (f x))^+2)%:E, (C^+2)%:E.
  rewrite !real_total_integrand_graph lee_fin; split=> //; split=> //.
  by rewrite (ler_sqr (inner_norm_nonnegative hB (f x)) hC); exact: hBound x hx.
have hLe := @measure_integral_monotone R X nu hn _ _ _ _ hInt hConst hDom.
have hg := mulr_ge0 hC (sqrtr_ge0 mass).
have hge : (0 <= (C * Num.sqrt mass)%:E)%E := lee_tofin hg.
have hTwo : (0 < (2:R)) by rewrite ltr0n.
change (is_true (L <= (C * Num.sqrt mass)%:E)%E).
rewrite -(@extended_positive_power_order_embedding R L _ 2 hL0 hge hTwo).
rewrite /extended_positive_power (real_power_natural_exponent 2%N hg)
  exprMn (sqr_sqrtr hMass0); exact: hLe.
Qed.
