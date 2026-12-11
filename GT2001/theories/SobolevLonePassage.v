(** Gilbarg and Trudinger (2001), §7.5. On a domain of finite mass,
    convergence at a finite Sobolev exponent implies L1 convergence
    of the represented functions and derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric RealPower ConjugateExponents LpConjugatePair
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence FiniteMeasureBoundedNorm
  MeasureIntegralUniqueness MeasureNonnegativeIntegral RealTotalCharacteristicBounds
  MeasurableFunctionUP MeasurableTotalBasic
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  TotalLpPairingBound LinfinitySequenceEnvelope FunctionLatticeSeminormUP.
From GT2001 Require Import PotentialLpHolder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevLonePassage.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable p : R.
Hypothesis hp : 1 < p.
Local Notation q := (finite_conjugate_exponent p).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation Meas f := (@is_measure_measurable_function R X
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)] mu
  (total_scalar_function f)).

Theorem gt_7_5_finite_mass_lone_bound (m : R) (f : X -> R) :
  0 <= m -> mu setT = m%:E -> L f ->
  exists a : R, Int (fun x => `|f x|) a /\ `|a| <= real_power m q^-1 * N f.
Proof.
move=> hm0 hmE hf.
have hq : 1 < q := finite_conjugate_exponent_strict hp.
have hOne : Meas (fun _ : X => 1).
  exact: (@measurable_total_constant R X
    [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)] mu hm 1).
have hI1 := @finite_measure_constant_integral R X mu hm m 1 hmE.
rewrite mul1r in hI1.
have hIp : Int (fun _ : X => real_power `|(1:R)| q) m.
  rewrite normr1 real_power_one_base.
  apply: (measure_integral_graph_equivalent _ hI1)=> x z.
  by rewrite real_total_integrand_graph.
have [hW hNorm] := @gt_scalar_lp_of_power R X mu hm q (fun _ : X => 1) m
  (ltW hq) hm0 hOne hIp.
have hF := @total_scalar_lp_absolute R X mu hm p%:E f hf.
have hPair : is_lp_conjugate_pair p%:E q%:E by left; exists p.
have [a [ha hb]] := @total_lp_pairing_integral_bound R X mu hm p%:E q%:E
  (fun x => `|f x|) (fun _ => 1) hPair hF hW.
have he : (fun x => `|f x| * 1) = (fun x => `|f x|).
  by apply: funext=> x; rewrite mulr1.
rewrite he in ha.
exists a; split=> //.
rewrite hNorm mulrC in hb; apply: le_trans hb _.
apply: (@ler_wpM2l R (real_power m q^-1) (real_power_nonnegative _ _)).
apply: (@finite_total_scalar_lp_norm_order R X mu hm p%:E _ _ hF hf)=> x.
by rewrite (ger0_norm (normr_ge0 (f x))).
Qed.

Corollary gt_7_5_finite_mass_lone (m : R) (f : X -> R) :
  0 <= m -> mu setT = m%:E -> L f -> total_scalar_lp mu 1%:E f.
Proof.
move=> hm0 hmE hf.
have [a [ha _]] := gt_7_5_finite_mass_lone_bound hm0 hmE hf.
have hNN := @real_total_nonnegative_almost R X mu hm (fun x => `|f x|) (fun _ => normr_ge0 _).
have [hI hI0] := @nonnegative_measurable_function_integral R X mu hm _ ha.1 hNN.
have ha0 : 0 <= a by move: hI0; rewrite (measure_integral_unique hI ha) lee_fin.
have haP : Int (fun x => real_power `|f x| 1) a.
  have he : (fun x => real_power `|f x| 1) = (fun x => `|f x|).
    by apply: funext=> x; rewrite real_power_one_exponent ?normr_ge0.
  by rewrite he.
exact: (@gt_scalar_lp_of_power R X mu hm 1 f a (lexx _) ha0 hf.2.1 haP).1.
Qed.
End SobolevLonePassage.
