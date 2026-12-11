(** Giusti (2003), Theorem 3.7, p. 92, exponent p > 1.
    Apply Hölder to |u|^r |Du| and identify the first norm using
    the exponent identity r p' = p*. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology normedtype ring.
From Federer Require Import RealPower RealPowerContinuity ConjugateExponents LpConjugatePair RealNormUP NormMetric
  RealMetricBackground MeasureUP MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarMeasurability
  TotalScalarPairingValue TotalLpPairingBound RadialHolderExtensionPolar.
From GT2001 Require Import PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevSubcriticalHolder.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis hm : is_measure mu.
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation RT := (real_line_metric R).
Local Notation M f := (@is_measure_measurable_function R X ST mu (total_scalar_function f)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (p r : R) (u g : X -> R).
Hypotheses (hp : 1 < p) (hr : 0 < r).
Local Notation q := (finite_conjugate_exponent p).
Local Notation pStar := (r*q).
Local Notation f := (fun x => real_power `|u x| r).

Theorem giusti_3_7_critical_holder a b :
  M u -> M g -> (forall x, 0 <= g x) ->
  Int (fun x => real_power `|u x| pStar) a -> Int (fun x => real_power (g x) p) b ->
  exists d, Int (fun x => f x*g x) d /\
    d <= real_power (real_power a pStar^-1) r*real_power b p^-1.
Proof.
move=> hu hg hg0 ha hb.
have hq := finite_conjugate_exponent_strict hp.
have hq0 := lt_trans (@ltr01 R) hq.
have hpStar : 0 < pStar := mulr_gt0 hr hq0.
have hA : 0 <= a.
  by move: (@total_integral_nonnegative R X mu _ _ hm (fun x => real_power_nonnegative _ _) ha); rewrite lee_fin.
have hB : 0 <= b.
  by move: (@total_integral_nonnegative R X mu _ _ hm (fun x => real_power_nonnegative _ _) hb); rewrite lee_fin.
have hF : M f.
  apply: (@total_scalar_continuous_operation R X mu hm u (fun y : RT => (real_power `|y| r : RT)))=> //.
  exact: (@real_power_continuous_comp R RT _ r norm_continuous (fun y : RT => normr_ge0 y) hr).
have eF : (fun x => real_power `|f x| q) = fun x => real_power `|u x| pStar.
  by apply: funext=> x; rewrite (ger0_norm (real_power_nonnegative _ _)) real_power_positive_iterate ?normr_ge0.
have eG : (fun x => real_power `|g x| p) = fun x => real_power (g x) p.
  by apply: funext=> x; rewrite (ger0_norm (hg0 x)).
have [hLpF hNormF] := @gt_scalar_lp_of_power R X mu hm q f a (ltW hq) hA hF ltac:(by rewrite eF).
have [hLpG hNormG] := @gt_scalar_lp_of_power R X mu hm p g b (ltW hp) hB hg ltac:(by rewrite eG).
have hPair : is_lp_conjugate_pair p%:E q%:E by left; exists p.
have [hI hBound] := @total_lp_pairing_specification_and_bound R X mu hm p%:E q%:E g f hPair hLpG hLpF.
pose c := total_scalar_pairing mu g f.
exists c; split.
- have e : (fun x => f x*g x) = fun x => g x*f x by apply: funext=> x; rewrite mulrC.
  by rewrite e.
apply: le_trans (ler_norm c) _.
have er : pStar^-1*r=q^-1.
  by rewrite invfM -mulrA [q^-1*r]mulrC mulrA mulVf ?gt_eqF // mul1r.
rewrite real_power_positive_iterate ?hA ?invr_gt0 // er.
by rewrite hNormG hNormF mulrC in hBound.
Qed.
End SobolevSubcriticalHolder.
