(** Giusti (2003), Theorem 2.14, pp. 67–68. Hölder's inequality
    bounds the lower moment needed to recover the mean of the output. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureIntegralUP
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP
  RealPower RealPowerContinuity ConjugateExponents ScalarNormalizationRegularity
  RealMetricBackground NormPowerScalar MeasurableTotalBasic BorelFunctionBasic.
From Giusti2003 Require Import PartitionOscillationPower StampacchiaMomentMeasurability
  MarcinkiewiczMeasurableCuts.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteMeasureInclusion.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_2_14_lower_moment_bound (g : X -> R) (m s p b : R) :
  0 <= m -> mu setT = m%:E -> 0 < s -> s < p -> (forall x, 0 <= g x) ->
  Int (fun x => real_power (g x) p) b ->
  exists c : R, 0 <= c /\ Int (fun x => real_power (g x) s) c /\
    c <= real_power b (s/p) * real_power m (1-s/p).
Proof.
move=> hm hM hs hsp hg hP.
have hp : 0 < p := lt_trans hs hsp.
pose rho := p/s.
pose tau := finite_conjugate_exponent rho.
have hrho : 1 < rho by rewrite /rho ltr_pdivlMr // mul1r.
have htau := finite_conjugate_exponent_strict hrho.
have hSum := finite_conjugate_exponent_reciprocals hrho.
have eRho : rho^-1 = s/p by rewrite /rho invf_div.
have eTau : tau^-1 = 1-s/p.
  apply: (addIr (s/p)); rewrite subrK addrC -eRho; exact: hSum.
have hMeas := @giusti_2_14_measurable_length_from_power R X mu hMu g p b hp hg hP.
pose f (x : X) := (real_power (g x) s : R).
have hf x : `|f x| = f x := ger0_norm (real_power_nonnegative _ _).
have hF := @giusti_marcinkiewicz_abs_power R X mu hMu g s hs hMeas.
have e : (fun x => (real_power `|g x| s : real_line_metric R)) = f.
  apply: funext=> x; by rewrite (ger0_norm (hg x)).
rewrite e in hF.
pose hAbs := scalar_absolute_value_norm R.
pose S := real_norm_metric_space hAbs.
have hFs : is_measure_measurable_function mu (partial_function_total (f : X -> S)).
  exact: (@measurable_total_borel_postcomposition R X (real_line_metric R) S mu hMu
    f (fun x => x) hF (continuous_borel_function (@real_scalar_norm_identity_continuous R))).
have eP : (fun x => real_power `|f x| rho) = fun x => real_power (g x) p.
  apply: funext=> x; rewrite hf /f real_power_positive_iterate ?hg ?hs ?(lt_trans ltr01 hrho) //.
  by rewrite /rho mulrC divfK ?gt_eqF.
have hI : Int (fun x => real_power `|f x| rho) b by rewrite eP.
have [c [hc [hC hB]]] := @giusti_2_14_cell_lone_holder R X R^o _ hAbs mu hMu
  f m rho tau b hM hrho htau hSum hFs hI.
have eAbs : (fun x => `|f x|) = f := funext hf.
rewrite eAbs in hC.
exists c; split; first exact: hc.
split; first exact: hC.
by rewrite -eTau -eRho.
Qed.
End FiniteMeasureInclusion.
