(** Giusti (2003), Theorems 2.12 and 2.13, pp. 64–66.
    The level integrand in the distribution formula is measurable for
    every measurable nonnegative length field and exponent above one. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostBasic MeasureFiniteClosure MeasureSplit
  MeasureIntegralUP MeasureIntegralGraphEquivalence LebesgueScalarMeasure
  EuclideanLebesgueBoxes RealMetricBackground RealPower PartialFunctionUP
  PartialFunctionBasic PartialFunctionPreimages MeasurableFunctionUP MeasurableTotalBasic
  ProductMeasure CountablyMeasurableUP MeasurableRealEmbedding ScalarRemainderMeasurability
  ExtendedRealOrderTopology SummableRealFunctionUP TopologicalBorel.
From Giusti2003 Require Import MarcinkiewiczMeasurableCuts MarcinkiewiczDistributionIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DistributionMeasurable.
Variable R : realType.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).
Local Notation Meas m f := (is_measure_measurable_function m (partial_function_total f)).

Lemma giusti_marcinkiewicz_level_identity :
  Meas Leb (fun t : R => (t : real_line_metric R)).
Proof.
constructor.
- by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hLeb.
move=> A hA; rewrite partial_function_total_preimage.
exact: lebesgue_scalar_borel_measurable (open_borel_set hA).
Qed.

Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable u : X -> real_line_metric R.
Hypothesis hU : Meas mu u.
Local Notation prod := (product_measure hLeb hMu).
Local Notation hProd := (product_measure_is_measure hLeb hMu).

Theorem giusti_2_12_distribution_slice_measurable (p : R) :
  1 < p ->
  Meas prod (fun z : R*X =>
      ((giusti_distribution_slice p (u z.2) z.1)%:E : extended_real_line R)).
Proof.
move=> hp.
have hId := giusti_marcinkiewicz_level_identity.
have hT := @giusti_marcinkiewicz_first_coordinate R R X Leb mu hLeb hMu _ hId.
have hp1 : 0 < p-1 by rewrite subr_gt0.
have hW := giusti_marcinkiewicz_real_scale hProd p
  (giusti_marcinkiewicz_abs_power hProd hp1 hT).
pose B := [set z : R*X | (z.1 < u z.2) && (0 < z.1)].
have hA : measure_measurable prod B.
  have e : B = [set z : R*X | z.1 < u z.2] `&` [set z : R*X | 0 < z.1].
    apply/seteqP; split=> z; by move/andP.
  rewrite e; apply: (measure_measurable_intersection hProd).
  - exact: (@giusti_marcinkiewicz_product_order_cut R R X Leb mu hLeb hMu _ _ hId hU).
  apply: (measurable_total_real_strict_comparison hProd _ hT).
  exact: (@measurable_total_constant R (R*X)%type (real_line_metric R) prod hProd 0).
have hCut := giusti_marcinkiewicz_extended_cut hProd hW hA
  (fun z => iff_refl (B z)).
have e : (fun z : R*X => (if (z.1 < u z.2) && (0 < z.1)
     then p * real_power `|z.1| (p-1) else 0)%:E) =
  (fun z : R*X => (giusti_distribution_slice p (u z.2) z.1)%:E).
  apply: funext=> z.
  rewrite /giusti_distribution_slice /giusti_distribution_weight.
  case hx : (z.1 < u z.2); last by [].
  by case hz : (0 < z.1); rewrite // ger0_norm ?ltW // hz.
by rewrite -e.
Qed.

Theorem giusti_2_12_distribution_power (p : R) (v : \bar R) :
  1 < p -> (forall x, 0 <= u x) -> measure_countably_measurable mu setT ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (u x) p)) v ->
  is_measure_integral Leb (partial_function_total (fun t =>
    ((giusti_distribution_weight p t)%:E * mu [set x | (t < u x)%R])%E)) v.
Proof.
move=> hp hu hCount hi.
apply: (@giusti_2_12_distribution_power_integral R X mu hMu u p v
  (lt_trans ltr01 hp) hu hCount _ (giusti_2_12_distribution_slice_measurable hp) hi).
move=> t.
apply: (measurable_total_real_strict_comparison hMu _ hU).
exact: (@measurable_total_constant R X (real_line_metric R) mu hMu t).
Qed.
End DistributionMeasurable.
