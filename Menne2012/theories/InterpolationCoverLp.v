(** Menne (2012), proof of Lemma 6.3, p. 38. Convert the
    finite covering bounds for the actual power integrals to
    bounds for the local and global Lebesgue seminorms. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology bigop.
From Federer Require Import RealNormUP NormMetric PartialFunctionUP PartialNormPower PartialZeroExtension ExtendedRealOrderTopology
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralBounds MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureSubsetIntegral MeasureLpPowerIntegral MeasurableNormPower MeasureNonnegativeLowerIntegral
  MeasurableFunctionUP MeasurableGraphEquivalence RestrictedFunctionMeasurability RestrictedIntegralIdentity
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarCutoff RealTotalCharacteristicBounds
  SummableRealFunctionUP RealPower RealPowerContinuity.
From GT2001 Require Import PotentialLpHolder.
From Menne2012 Require Import InterpolationCoverIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationCoverLp.
Variables (R : realType) (X : choiceType) (I : finType) (mu : set X -> \bar R).
Variables (S : set X) (F : I -> set X) (m : nat) (p : R) (u : X -> R).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation G := (total_scalar_function u).
Local Notation g := (fun x : X => real_power `|u x| p).
Local Notation measure A := (measure_restrict mu A).
Local Notation L A := (total_scalar_lp (measure A) p%:E).
Local Notation N A := (finite_total_scalar_lp_norm (measure A) p%:E).
Local Notation members x := [pred i : I | `[< F i x >]].

Theorem menne_6_3_cover_scalar_lp_bounds :
  is_measure mu -> 1 <= p -> measure_measurable mu S -> (forall i, measure_measurable mu (F i)) ->
  @is_measure_measurable_function R X (real_norm_metric_space hAbs) (measure S) G ->
  (forall i, F i `<=` S) -> S `<=` \bigcup_i F i -> (forall x, (#|members x| <= m)%N) ->
  (forall i, L (F i) u) -> L S u /\
  (real_power (N S u) p <= \sum_i real_power (N (F i) u) p <= m%:R*real_power (N S u) p).
Proof.
move=> measure_mu p1 measured_S measured_F measurable_u inside covers overlap local.
have p0 := lt_le_trans ltr01 p1.
have measure_A A := measure_restrict_is_measure measure_mu A.
have local_power i : is_measure_subset_integral mu (F i) (real_total_integrand g)
    (real_power (N (F i) u) p)%:E.
  apply: (@restricted_integral_zero_extension_iff R X mu measure_mu (F i) _ _ (measured_F i)).1.
  have norm_value := @finite_total_scalar_lp_norm_exact R X (measure (F i)) (measure_A (F i)) p%:E u (local i).
  have integral := @measure_power_integral_from_finite_lp_norm R X R^o abs hAbs
    (measure (F i)) (measure_A (F i)) p (N (F i) u) G p1 (local i).2.1 (esym norm_value).
  apply: (measure_integral_graph_equivalent _ integral)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  split; last by move=> e; exists (u x).
  by move=> [y [hy hz]]; change (u x=y) in hy; rewrite -hy in hz.
have cut_measured : is_measure_measurable_function mu (real_total_integrand (total_scalar_cutoff S g)).
  have measured_power := @measurable_norm_positive_power R X R^o abs hAbs (measure S) (measure_A S) p G p0 measurable_u.
  have extension := @restricted_measurable_zero_extension R X (extended_real_line R) mu measure_mu
    0%E S (partial_norm_power abs p G) measured_S measured_power.
  apply: (measurable_function_graph_equivalent _ extension)=> x z.
  rewrite -(total_scalar_cutoff_integrand_graph S g x z).
  case: (pselect (S x))=> Sx; last by rewrite !partial_function_zero_extension_off.
  rewrite !partial_function_zero_extension_on // /partial_norm_power real_total_integrand_graph /=.
  split; last by move=> e; exists (u x).
  by move=> [y [hy hz]]; change (u x=y) in hy; rewrite -hy in hz.
have [a [actual bounds]] := @menne_6_3_cover_integral_bounds R X I mu S F g
  (fun i => real_power (N (F i) u) p) m measure_mu (fun _ => real_power_nonnegative _ _)
  inside covers overlap cut_measured local_power.
have integral := (@restricted_integral_zero_extension_iff R X mu measure_mu S _ _ measured_S).2 actual.
have positive := @measure_lower_integral_nonnegative R X (measure S) (measure_A S) _
  (@real_total_nonnegative_almost R X (measure S) (measure_A S) g (fun _ => real_power_nonnegative _ _)).
have a0 : 0 <= a by move: positive; rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) integral.2.2) lee_fin.
have [member value] := @gt_scalar_lp_of_power R X (measure S) (measure_A S) p u a p1 a0 measurable_u integral.
split=> //.
by rewrite value real_power_inverse_power.
Qed.

End InterpolationCoverLp.
