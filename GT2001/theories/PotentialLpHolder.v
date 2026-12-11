(** Gilbarg and Trudinger (2001), Lemma 7.12, p. 160.
    The weighted Hölder step of (7.34) for q = p and r = 1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric RealPower RealPowerContinuity RealPowerSuccessor
  ConjugateExponents LpConjugatePair MeasureUP MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP MeasureLpNorm
  PartialNormPower ExtendedPositivePower MeasureRealLpMembership MeasureExponentDomain
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalLpPairingBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialLpHolder.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation Meas f := (is_measure_measurable_function mu (total_scalar_function f)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Lp p := (total_scalar_lp mu p%:E).
Local Notation lp p := (finite_total_scalar_lp_norm mu p%:E).

Lemma gt_scalar_lp_of_power (p : R) (f : X -> R) (a : R) :
  1 <= p -> 0 <= a -> Meas f ->
  Int (fun x => real_power `|f x| p) a ->
  Lp p f /\ lp p f = real_power a p^-1.
Proof.
move=> hp ha hf hi.
have hPow : is_measure_integral mu
    (partial_norm_power (fun z : R^o => `|z|) p (total_scalar_function f)) a%:E.
  apply: (measure_integral_graph_equivalent _ hi)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  split; first by move=> hz; exists (f x).
  by move=> [y [hy hz]]; change (f x = y) in hy; rewrite -hy in hz.
have hNorm := @measure_lp_norm_of_integral R X R^o (fun z : R^o => `|z|)
  (@scalar_absolute_value_norm R) mu p (total_scalar_function f) a%:E hm hp hf hPow.
rewrite /extended_positive_power /= in hNorm.
split.
- apply: (total_scalar_lp_finite_equivalence hm p f).2.
  exact: (@measurable_real_finite_norm_lp R X mu hm p (real_power a p^-1)
    (total_scalar_function f) hp hf hNorm).
- by rewrite /finite_total_scalar_lp_norm /total_scalar_lp_norm /measure_exponent_norm hNorm.
Qed.

Theorem gt_7_12_order_one_lp_pointwise (p : R) (K f : X -> R) (a b : R) :
  let q := finite_conjugate_exponent p in
  1 < p -> (forall x, 0 <= K x) -> 0 <= a -> 0 <= b ->
  Meas (fun x => real_power (K x) q^-1) ->
  Meas (fun x => real_power (K x) p^-1 * f x) ->
  Int K a -> Int (fun x => K x * real_power `|f x| p) b ->
  exists c : R, Int (fun x => K x * f x) c /\
    real_power `|c| p <= real_power a (p * q^-1) * b.
Proof.
move=> q hp hK ha hb hMeasK hMeasF hIntK hIntF.
have hq : 1 < q := finite_conjugate_exponent_strict hp.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hq0 : 0 < q := lt_trans ltr01 hq.
have hpInv : 0 < p^-1 by rewrite invr_gt0.
have hqInv : 0 < q^-1 by rewrite invr_gt0.
pose A x := real_power (K x) q^-1.
pose B x := real_power (K x) p^-1 * f x.
have hAK x : real_power `|A x| q = K x.
  rewrite /A ger0_norm ?real_power_nonnegative //.
  exact: real_power_inverse_power (hK x) hq0.
have hBK x : real_power `|B x| p = K x * real_power `|f x| p.
  rewrite /B normrM (ger0_norm (real_power_nonnegative (K x) p^-1)).
  by rewrite real_power_product ?real_power_nonnegative ?normr_ge0 //
    real_power_inverse_power.
have hEqA : (fun x => real_power `|A x| q) = K := funext hAK.
have hEqB : (fun x => real_power `|B x| p) =
    (fun x => K x * real_power `|f x| p) := funext hBK.
have [hA hNormA] := @gt_scalar_lp_of_power q A a (ltW hq) ha hMeasK
  (eq_ind_r (fun g => Int g a) hIntK hEqA).
have [hB hNormB] := @gt_scalar_lp_of_power p B b (ltW hp) hb hMeasF
  (eq_ind_r (fun g => Int g b) hIntF hEqB).
have hPair : is_lp_conjugate_pair p%:E q%:E by left; exists p.
have [c [hc hcB]] := @total_lp_pairing_integral_bound R X mu hm p%:E q%:E B A hPair hB hA.
have hEq : (fun x => B x * A x) = (fun x => K x * f x).
  apply: funext=> x; rewrite /A /B mulrAC.
  case: (eqVneq (K x) 0)=> [->|hx].
    by rewrite !real_power_zero_base ?gt_eqF // !mul0r.
  have hx0 : 0 < K x by rewrite lt_neqAle eq_sym hx (hK x).
  by rewrite -real_power_add_exponents_positive // (finite_conjugate_exponent_reciprocals hp)
    real_power_one_exponent.
exists c; split; first by rewrite -hEq.
rewrite hNormA hNormB in hcB.
have h := real_power_monotone (normr_ge0 c) hcB hp0.
rewrite real_power_product ?real_power_nonnegative // real_power_inverse_power // in h.
rewrite (real_power_positive_iterate ha hqInv hp0) mulrC in h.
by rewrite [p * q^-1]mulrC.
Qed.
End PotentialLpHolder.
