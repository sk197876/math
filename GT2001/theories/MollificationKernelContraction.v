(** Gilbarg and Trudinger (2001), Lemma 7.2, pp. 148–149, (7.15).
    The Fubini identity for the powered majorant and the
    pointwise Hölder estimate give the actual norm contraction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric ConjugateExponents RealPower RealPowerContinuity
  MeasureUP CountablyMeasurableUP ProductMeasure MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableNormPower MeasureIntegralUP MeasureIntegralUniqueness MeasureNonnegativeIntegral
  PartialFunctionUP PartialFunctionBasic
  TotalScalarLpUP TotalScalarLpFiniteSeminorm
  SummableRealFunctionUP RealTotalCharacteristicBounds VectorDaniellPairingMeasurability.
From GT2001 Require Import PotentialLpHolder.
From GT2001 Require Import MollificationFubiniMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Contraction.
Variables (R : realType) (X Y : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (hm : is_measure mu) (hn : is_measure nu).
Local Notation pi := (product_measure hm hn).
Variable p : R.
Local Notation q := (finite_conjugate_exponent p).
Local Notation P f := (fun x => real_power `|f x| p).
Local Notation Int v f a := (is_measure_integral v (real_total_integrand f) a%:E).
Local Notation Meas v f := (is_measure_measurable_function v (total_scalar_function f)).
Local Notation L v := (total_scalar_lp v p%:E).
Local Notation N v := (finite_total_scalar_lp_norm v p%:E).

Theorem gt_7_15_probability_kernel_contraction (K : X -> Y -> R)
    (f : Y -> R) (u b : X -> R) a :
  1 < p -> 0 <= a ->
  measure_countably_measurable mu setT -> measure_countably_measurable nu setT ->
  (forall x y, 0 <= K x y) ->
  is_measure_measurable_function pi (real_total_integrand (fun z : X*Y => K z.1 z.2*P f z.2)) ->
  Meas nu f -> Meas mu u ->
  (forall x, Meas nu (fun y => real_power (K x y) q^-1)) ->
  (forall x, Meas nu (fun y => real_power (K x y) p^-1*f y)) ->
  (forall y, Int mu (fun x => K x y) 1) ->
  (forall x, Int nu (K x) 1) ->
  (forall x, Int nu (fun y => K x y*P f y) (b x)) ->
  (forall x, Int nu (fun y => K x y*f y) (u x)) ->
  Int nu (P f) a -> L mu u /\ L nu f /\ N mu u <= N nu f.
Proof.
move=> hp ha hMu hNu hK hP hf hu hRoot hWeighted hMassX hMassY hb hU hA.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hb0 x : 0 <= b x.
  have hPos := @real_total_nonnegative_almost R Y nu hn
    (fun y => K x y*P f y) (fun y => mulr_ge0 (hK x y) (real_power_nonnegative _ _)).
  have [hI hI0] := @nonnegative_measurable_function_integral R Y nu hn _ (hb x).1 hPos.
  by move: hI0; rewrite (measure_integral_unique hI (hb x)) lee_fin.
have hDom x : `|P u x| <= b x.
  have [d [hd hD]] := @gt_7_12_order_one_lp_pointwise R Y nu hn p (K x) f
    1 (b x) hp (hK x) ler01 (hb0 x) (hRoot x) (hWeighted x) (hMassY x) (hb x).
  have e : d = u x := EFin_inj (measure_integral_unique hd (hU x)).
  by rewrite e real_power_one_base mul1r in hD; rewrite ger0_norm ?real_power_nonnegative.
have hbMass := @gt_7_15_fubini_probability_kernel R X Y mu nu hm hn K (P f) b a
  hMu hNu hK (fun _ => real_power_nonnegative _ _) hP hMassX hb hA.
have hUmeas : is_measure_measurable_function mu (real_total_integrand (P u)).
  have hPow := @measurable_norm_positive_power R X R^o (fun z : R^o => `|z|)
    (@scalar_absolute_value_norm R) mu hm p (total_scalar_function u) hp0 hu.
  apply: (@measurable_function_graph_equivalent R X _ mu _ _ _ hPow)=> x z.
  rewrite real_total_integrand_graph.
  split.
  - move=> [w [hw hz]]; change (u x=w) in hw; by rewrite hw.
  by move=> hz; exists (u x).
have [c [hc hC]] := @real_total_dominated_integral R X mu hm _ _ _ hUmeas hbMass hDom.
have hU0 := @real_total_nonnegative_almost R X mu hm (P u) (fun _ => real_power_nonnegative _ _).
have [hI hI0] := @nonnegative_measurable_function_integral R X mu hm _ hUmeas hU0.
have hc0 : 0 <= c by move: hI0; rewrite (measure_integral_unique hI hc) lee_fin.
have [hLpU hNormU] := @gt_scalar_lp_of_power R X mu hm p u c (ltW hp) hc0 hu hc.
have [hLpF hNormF] := @gt_scalar_lp_of_power R Y nu hn p f a (ltW hp) ha hf hA.
split=> //; split=> //.
rewrite hNormU hNormF; apply: real_power_monotone hc0 _ _.
- exact: le_trans (ler_norm c) hC.
by rewrite invr_gt0.
Qed.
End Contraction.
