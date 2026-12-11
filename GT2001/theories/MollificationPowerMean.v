(** Gilbarg and Trudinger (2001), §7.2, pp. 147–148.
    The scalar pth-power estimate for a normalised mollifier
    is Hölder with the probability measure having that density. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureIntegralUP
  MeasureIntegralAbsolute MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  PartialFunctionUP MeasurableFunctionUP SummableRealFunctionUP
  TotalScalarLpUP RealPower RealPowerContinuity VectorDaniellPairingMeasurability.
From GT2001 Require Import SobolevLonePassage PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MollificationPowerMean.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma gt_7_2_probability_average_power_bound (f : X -> R) (a b : R) :
  1 < p -> mu setT = 1%:E -> 0 <= a ->
  is_measure_measurable_function mu (total_scalar_function f) ->
  Int (fun x => real_power `|f x| p) a -> Int f b ->
  real_power `|b| p <= a.
Proof.
move=> hp hMass ha0 hMeas ha hb.
have [hF hN] := @gt_scalar_lp_of_power R X mu hm p f a (ltW hp) ha0 hMeas ha.
have [d [hd hB]] := @gt_7_5_finite_mass_lone_bound R X mu hm p hp 1 f
  ler01 hMass hF.
rewrite real_power_one_base mul1r hN in hB.
have [z [hz hAbs]] := @real_total_dominated_integral R X mu hm _ _ _ hb.1 hd
  (fun x => lexx `|f x|).
have e := EFin_inj (measure_integral_unique hz hb).
rewrite e in hAbs.
have h := le_trans hAbs (le_trans (ler_norm d) hB).
have hPower := @real_power_monotone R _ _ p (normr_ge0 _) h (lt_trans ltr01 hp).
by rewrite (@real_power_inverse_power R a p ha0 (lt_trans ltr01 hp)) in hPower.
Qed.
End MollificationPowerMean.
