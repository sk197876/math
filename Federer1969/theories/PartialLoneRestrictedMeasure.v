(** Federer (1969), 4.1.28, p. 385:
    the original partial summable area density may
    be integrated over its actual measurable carrier.
    Restricting the measure preserves L1 membership and
    every original partial value, by 2.4.10,
    p. 85, and 2.5.10, p. 101. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric VectorDaniellHypotheses PartialFunctionUP
  PartialFunctionBasic PartialFunctionExtensionUP MeasureUP MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasurableFunctionUP MeasurableNormedBasic MeasureLpMembershipUP
  MeasureLpNorm MeasureLpAlmostEquality MeasureLoneNormIntegral
  TotalVectorNormIntegrability MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableSubsetRestriction RestrictedAlmostEverywhere RestrictedFunctionMeasurability
  RestrictedIntegralIdentity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [partial_lone_restricted_measure]: the actual
    partial density is unchanged when its measure
    is restricted to a measurable subset,
    supporting the carrier in 4.1.28, p. 385. *)
Theorem partial_lone_restricted_measure (R : realType) (X : choiceType)
    (V : lmodType R) (N : V -> R) (hN : is_real_norm N)
    (mu : set X -> \bar R) (hMu : is_measure mu)
    (A : set X) (eta : partial_function X (real_norm_metric_space hN)) :
  is_separable_normed_space hN -> measure_measurable mu A ->
  is_measure_lp_function mu 1%R eta ->
  is_measure_lp_function (measure_restrict mu A) 1%R eta.
Proof.
move=> hSep hA hEta.
have [g [hExtension [hAlmost hGMeas]]] :=
  @measurable_normed_total_representative R X V N hN mu hMu eta hEta.2.1.
have hGLp := @measure_lp_function_almost_equal R X V N hN mu hMu 1%R
  eta (partial_function_total g) hEta hAlmost.
have hNorm := @measure_lone_norm_integral R X V N hN mu hMu (partial_function_total g) hGLp.
have hNonnegative := @measure_lp_norm_nonnegative R X V N hN mu 1%R
  (partial_function_total g) hMu (lexx _) hGMeas.1.
have hFinite : measure_lp_norm mu N 1%R (partial_function_total g) \is a fin_num.
  rewrite (ge0_fin_numE hNonnegative); exact: hGLp.2.2.1.
rewrite -(fineK hFinite) in hNorm.
have hIntegral : is_measure_summable mu (real_total_integrand (fun x => N (g x))).
  exists (fine (measure_lp_norm mu N 1%R (partial_function_total g))).
  exact: (@measure_integral_graph_equivalent R X mu _ _ _
    (@total_vector_norm_power_one_graph R X V N hN g) hNorm).
have [b hB] := @summable_measurable_zero_extension R X mu hMu A
  (real_total_integrand (fun x => N (g x))) hA hIntegral.
have hRestrictedIntegral := (@restricted_integral_zero_extension_iff R X mu hMu A
  (real_total_integrand (fun x => N (g x))) b%:E hA).2 hB.
pose gamma := measure_restrict mu A.
pose hGamma := measure_restrict_is_measure hMu A.
have hRestrictedMeas := @measurable_function_for_restricted_measure R X
  (real_norm_metric_space hN) mu hMu A (partial_function_total g) hGMeas.1.
have hGRestricted := @total_vector_lone_from_norm_integral R X V N hN gamma hGamma g b
  hSep hRestrictedMeas hRestrictedIntegral.
have hAgreement : measure_almost_equal gamma (partial_function_total g) eta.
  exact: (@almost_everywhere_for_restricted_measure R X mu hMu A
    (partial_function_agreement (partial_function_total g) eta)
    (@measure_almost_equal_sym R X (real_norm_metric_space hN) mu eta
      (partial_function_total g) hAlmost)).
exact: (@measure_lp_function_almost_equal R X V N hN gamma hGamma 1%R
  (partial_function_total g) eta hGRestricted hAgreement).
Qed.
