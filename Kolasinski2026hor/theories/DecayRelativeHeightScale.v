(** Kolasiński, Lemma 9.21. Convert the vertical L2 bound on the
    restricted weight to the normalisation of Definition 9.8. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasureSubsetIntegral RestrictedIntegralIdentity
  PartialFunctionUP PartialFunctionBasic PartialNormPower PartialFunctionPostcomposition
  RealNormUP NormMetric MeasurableFunctionUP SummableRealFunctionUP TotalScalarLpUP MeasureExponentDomain
  MeasureLpNorm RealPower RealPowerNaturalHausdorff RealPowerContinuity RealPowerDivision
  RealPowerPositiveBaseIterate ExtendedPositivePower.
From MK2 Require Import DecayExcess.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRelativeHeightScale.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (S : set X) (d : X -> R).
Variables (s w : R) (m : nat).
Local Notation small := (measure_restrict mu S).
Local Notation d2 := (real_total_integrand (fun x => (d x)^+2)).

Theorem mk2_9_21_normalised_vertical_ltwo :
  is_measure mu -> measure_measurable mu S -> 0 < s -> 0 <= w ->
  (forall x, 0 <= d x) -> is_measure_measurable_function small (total_scalar_function d) ->
  is_measure_subset_integral mu S d2 w%:E ->
  mk2_9_8_normalised_excess s m (measure_subset_upper_integral mu S d2) =
    ((real_power s (- (m%:R/2)))%:E * total_scalar_lp_norm small (2:R)%:E d)%E.
Proof.
move=> measure_mu measurable_S s0 w0 d0 measurable_d vertical.
have measure_small := measure_restrict_is_measure measure_mu S.
have integral := (@restricted_integral_zero_extension_iff R X mu measure_mu S d2 w%:E measurable_S).2 vertical.
have graph x y : partial_function_graph d2 x y <->
    partial_function_graph (partial_norm_power (fun a : R => `|a|) 2 (total_scalar_function d)) x y.
  rewrite real_total_integrand_graph.
  have square : real_power `|d x| 2 = (d x)^+2.
    rewrite (ger0_norm (d0 x)).
    exact: (@real_power_natural_exponent R (d x) 2 (d0 x)).
  split.
  - move=> value; exists (d x); split; first reflexivity.
    by rewrite square.
  move=> [a [value power]].
  change (d x = a) in value; move: power; by rewrite -value square.
have power_integral := @measure_integral_graph_equivalent R X small _ _ w%:E graph integral.
have norm_value : total_scalar_lp_norm small (2:R)%:E d = extended_positive_power w%:E (2:R)^-1.
  exact: (@measure_lp_norm_of_integral R X R^o (fun a : R => `|a|) (scalar_absolute_value_norm R)
    small 2 (total_scalar_function d) w%:E measure_small ltac:(by rewrite ler1n) measurable_d power_integral).
have value : measure_subset_upper_integral mu S d2 = w%:E :=
  measure_upper_integral_unique (measure_upper_integral_specification _ _) vertical.2.1.
rewrite value norm_value /mk2_9_8_normalised_excess -EFinM /extended_positive_power -EFinM.
congr (_%:E).
have power0 : 0 < s^+m := exprn_gt0 m s0.
have inverse0 : 0 <= s^-m by rewrite invr_ge0; exact: ltW power0.
rewrite (@real_power_product R (s^-m) w (1/2) inverse0 w0) div1r
  (@real_power_inverse_base R (s^+m) ((2:R)^-1) power0).
rewrite (@real_power_negative_exponent R s (m%:R/2) s0) -{1}(@real_power_natural_exponent R s m (ltW s0)).
by rewrite (@real_power_positive_base_iterate R s m%:R ((2:R)^-1) s0).
Qed.

End DecayRelativeHeightScale.
