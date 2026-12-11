(** Gilbarg and Trudinger (2001), Lemmas 7.1 and 7.2, pp. 148–149.
    Uniform convergence with a fixed set of finite measure
    controlling the support gives convergence in the Lebesgue norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureBasic MeasureIntegralUP MeasurableFunctionUP
  MeasureCharacteristicIntegral SummableRealNormed
  CharacteristicFunctionUP CharacteristicFunctionSealed SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP RealPower.
From GT2001 Require Import PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UniformLp.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Local Notation G := (@total_scalar_function R X).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).

Lemma gt_7_1_finite_support_norm_bound (F : X -> R) (C : set X) (m d : R) :
  1 <= p -> 0 <= m -> 0 <= d -> measure_measurable mu C -> mu C = m%:E ->
  @is_measure_measurable_function R X (real_norm_metric_space (scalar_absolute_value_norm R)) mu (G F) ->
  (forall x, C x -> `|F x| <= d) -> (forall x, ~ C x -> F x=0) ->
  L F /\ N F <= d*real_power m p^-1.
Proof.
move=> hp hm0 hd hC hmE hF hBound hOff.
pose chi := @CharacteristicFunction.value R X C.
have hChi := @CharacteristicFunction.laws R X C.
have hChiI : is_measure_integral mu (real_total_integrand chi) m%:E.
  rewrite -hmE.
  exact: (@measure_characteristic_integral R X mu hm C chi hChi hC).
have hChiM := @real_integrand_measurable_scalar_norm R X mu hm chi hChiI.1.
have hNZ : p != 0 by rewrite gt_eqF //; exact: lt_le_trans ltr01 hp.
have eChi : (fun x => real_power `|chi x| p) = chi.
  apply: funext=> x; rewrite /chi.
  case: (pselect (C x))=> hx.
  - by rewrite (characteristic_on_set hChi hx) normr1 real_power_one_base.
  by rewrite (characteristic_off_set hChi hx) normr0 (real_power_zero_base hNZ).
have [hChiLp hNorm] := @gt_scalar_lp_of_power R X mu hm p chi m hp hm0 hChiM
  (eq_ind_r (fun f => is_measure_integral mu (real_total_integrand f) m%:E) hChiI eChi).
pose B x := d*chi x.
have hBLp : L B := @total_scalar_lp_scale R X mu hm p%:E d chi hChiLp.
have hDom x : `|F x| <= `|B x|.
  rewrite /B normrM (ger0_norm hd) /chi.
  case: (pselect (C x))=> hx.
  - by rewrite (characteristic_on_set hChi hx) normr1 mulr1; exact: hBound.
  by rewrite (characteristic_off_set hChi hx) (hOff x hx) normr0 mulr0.
have hFLp := @total_scalar_lp_domination R X mu hm p%:E B F hBLp hF hDom.
split=> //.
have h := @finite_total_scalar_lp_norm_order R X mu hm p%:E F B hFLp hBLp hDom.
rewrite /B (function_seminorm_scale (finite_total_scalar_lp_norm_laws hm p%:E) d hChiLp)
  hNorm (ger0_norm hd) in h.
exact: h.
Qed.
End UniformLp.
