(** Giusti (2003), section 3.4, p. 95. Take the root of the
    finite-volume Hölder inequality. This permits the small
    reduction of the initial exponent in the critical case. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureLpPowerIntegral PartialNormPower PartialFunctionBasic SummableRealFunctionUP
  RealPower TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import StampacchiaFiniteMeasureInclusion.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevFiniteMassEmbedding.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation I f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation L p f := (total_scalar_lp mu p%:E f).
Local Notation N p f := (finite_total_scalar_lp_norm mu p%:E f).

Theorem giusti_3_4_finite_mass_lp_inclusion (f : X -> R) (mass s p : R) :
  0 <= mass -> mu setT=mass%:E -> 1 <= s -> s < p -> L p f ->
  L s f /\ N s f <= real_power mass (s^-1-p^-1)*N p f.
Proof.
move=> hm0 hmE hs hsp hf.
have hs0 : 0 < s := lt_le_trans ltr01 hs.
have hp0 : 0 < p := lt_trans hs0 hsp.
have hp := le_trans hs (ltW hsp).
have hi : 0 < s^-1 by rewrite invr_gt0.
have hsp0 : 0 < s/p by rewrite divr_gt0.
have hDiff : 0 < 1-s/p by rewrite subr_gt0 ltr_pdivrMr // mul1r.
pose a := N p f.
have ha : 0 <= a := function_seminorm_nonnegative (@finite_total_scalar_lp_norm_laws R X mu hm p%:E) hf.
have hNorm := esym (@finite_total_scalar_lp_norm_exact R X mu hm p%:E f hf).
have hA := @measure_power_integral_from_finite_lp_norm R X R^o NS GS mu hm p a
  (total_scalar_function f) hp hf.2.1 hNorm.
have hPow : I (fun x => real_power `|f x| p) (real_power a p).
  apply: (measure_integral_graph_equivalent _ hA)=> x y.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  split; first by move=> [b [hb hE]]; change (f x=b) in hb; rewrite -hb in hE.
  by move=> hx; exists (f x).
have [c [hc [hC hB]]] := @giusti_2_14_lower_moment_bound R X mu hm
  (fun x => `|f x|) mass s p (real_power a p) hm0 hmE hs0 hsp (fun x => normr_ge0 _) hPow.
have [hL hO] := @gt_scalar_lp_of_power R X mu hm s f c hs hc hf.2.1 hC.
split=> //; rewrite hO.
have eS : real_power (real_power a p) (s/p) = real_power a s.
  rewrite real_power_positive_iterate //.
  by rewrite mulrC divfK ?gt_eqF.
have eMass : (1-s/p)*s^-1=s^-1-p^-1.
  have e : (s / p) * s^-1 = (s * s^-1) * p^-1 by ring.
  by rewrite mulrBl mul1r e mulfV ?gt_eqF // mul1r.
have h := @real_power_monotone R c _ s^-1 hc hB hi.
rewrite eS real_power_product ?real_power_nonnegative // in h.
have eA : real_power (real_power a s) s^-1=a.
  by rewrite real_power_positive_iterate // mulfV ?gt_eqF // real_power_one_exponent.
have eM : real_power (real_power mass (1-s/p)) s^-1=real_power mass (s^-1-p^-1).
  by rewrite real_power_positive_iterate // eMass.
by rewrite eA eM mulrC in h.
Qed.
End SobolevFiniteMassEmbedding.
