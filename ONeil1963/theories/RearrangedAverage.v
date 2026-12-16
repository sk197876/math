(** O'Neil (1963), Definition 1.2, p. 130. The maximal
    rearrangement is the mean of the decreasing rearrangement
    on the initial interval of the indicated length. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology num_normedtype ring.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  RestrictedAlmostEverywhere PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci ExtendedRealOrderTopology
  MeasureIntegralBounds MeasureSubsetIntegral MeasureIntegralUniqueness MeasureUpperIntegralMonotone
  RestrictedUpperIntegral PositiveCharacteristicMeasurability LebesgueScalarMeasure EuclideanLebesgueBoxes.
From ONeil1963 Require Import DistributionRearrangement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedAverage.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation star := (@oneil_1_2_rearrangement R X mu f).
Local Notation I t := [set u : R | u \in `]0,t[].
Local Notation integrand := (partial_function_total (fun x => (star x : extended_real_line R))).

Definition oneil_1_2_rearranged_average (t : R) : \bar R :=
  ((t^-1)%:E * measure_subset_upper_integral Leb (I t) integrand)%E.

Theorem oneil_1_2_rearrangement_below_average (t : R) :
  0 < t -> (star t <= oneil_1_2_rearranged_average t)%E.
Proof.
move=> t0.
pose nu := measure_restrict Leb (I t).
have measure_Leb := lebesgue_scalar_is_measure R.
have measure_nu := measure_restrict_is_measure measure_Leb (I t).
have volume : nu setT = t%:E.
  by rewrite /nu /measure_restrict setIT lebesgue_scalar_open_interval ?ltW // subr0.
pose constant := partial_function_total (fun _ : R => (star t : extended_real_line R)).
have integral := @nonnegative_extended_constant_integral R R nu measure_nu (star t)
  (@oneil_1_2_rearrangement_nonnegative R X mu f t).
have value := measure_upper_integral_unique (measure_upper_integral_specification _ _) integral.2.1.
have order : measure_almost_everywhere nu (partial_extended_le_locus constant integrand).
  apply: (@restricted_almost_everywhere_iff R R Leb (I t) _).2.
  apply: (@measure_almost_everywhere_mono R R Leb measure_Leb _ _ _ (measure_almost_everywhere_true measure_Leb)).
  move=> u _; rewrite /mkset in_itv /= => /andP[_ ut].
  exists (star t), (star u); split; first reflexivity.
  split; first reflexivity.
  exact: (@oneil_1_2_rearrangement_antitone R X mu f u t (ltW ut)).
have bound := @measure_upper_integral_monotone R R nu measure_nu constant integrand order.
have restricted := @restricted_upper_integral_zero_extension R R Leb measure_Leb (I t) integrand
  (@lebesgue_scalar_open_interval_measurable R 0 t).
rewrite value volume restricted in bound.
have inverse0 : (0 <= (t^-1)%:E)%E by rewrite lee_fin invr_ge0 ltW.
have scaled := lee_wpmul2l inverse0 bound.
have cancel : ((t^-1)%:E * (star t*t%:E) = star t)%E.
  by rewrite (muleC (star t) t%:E) muleA -EFinM mulVf ?gt_eqF // mul1e.
by rewrite cancel in scaled.
Qed.

End RearrangedAverage.
