(** Federer (1969), 5.2.3, p. 536: replacing a local field
    by zero outside the cutoff ball gives exactly its local
    norm, by the restriction identity of 2.4.10, p. 85. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import InnerProductUP InnerNorm InnerMetric
  PartialFunctionUP PartialZeroExtension PartialZeroExtensionLaws
  PartialNormPower ExtendedRealOrderTopology RealPower ExtendedPositivePower
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableZeroExtension
  MeasureRestriction RestrictedFunctionMeasurability MeasureIntegralUP MeasureIntegralGraphEquivalence
  RestrictedIntegralIdentity EllipticL2 EllipticL2SquaredIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_l2_norm_zero_extension]: the local
    ball L² norms in Federer 5.2.3, p. 536, are the original
    restricted norms with extension by zero outside the ball. *)
Theorem elliptic_l2_norm_zero_extension (R : realType) (X : choiceType)
    (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B)
    (mu : set X -> \bar R) (hm : is_measure mu) (S : set X)
    (f : partial_function X (inner_metric_space hB)) :
  measure_measurable mu S -> is_measure_measurable_function mu f ->
  elliptic_l2_norm mu (partial_function_zero_extension 0 S f) =
    elliptic_l2_norm (measure_restrict mu S) f.
Proof.
move=> hS hf.
pose T := inner_metric_space hB.
pose N := inner_norm hB.
pose g := @partial_function_zero_extension X T 0 S f.
pose nu := measure_restrict mu S.
pose hn := measure_restrict_is_measure hm S.
have hfr := @measurable_function_for_restricted_measure R X T mu hm S f hf.
have hgr := @measurable_zero_extension R X T mu hm 0 S f hS hf.
have hI := elliptic_l2_squared_integral hn hfr.
pose a := extended_positive_power (elliptic_l2_norm nu f) 2%R.
change (is_measure_integral nu (partial_norm_power N 2%R f) a) in hI.
have hTotal := (@restricted_integral_zero_extension_iff R X mu hm S
  (partial_norm_power N 2%R f) a hS).1 hI.
have hZ : (real_power (N 0) 2%R)%:E = 0%E.
  by rewrite /N inner_norm0 real_power_zero_base ?pnatr_eq0.
have hGI : is_measure_integral mu (partial_norm_power N 2%R g) a.
  apply: (@measure_integral_graph_equivalent R X mu _ _ _ _ hTotal)=> x y.
  symmetry; exact: (@partial_zero_extension_postcompose X T (extended_real_line R)
    0 0 S f (fun z : T => (real_power (N z) 2%R)%:E) x y hZ).
have hOrig := @elliptic_l2_norm_of_integral R X nu V B hB f a hn hfr hI.
have hLift := @elliptic_l2_norm_of_integral R X mu V B hB g a hm hgr hGI.
exact: eq_trans hLift (esym hOrig).
Qed.
