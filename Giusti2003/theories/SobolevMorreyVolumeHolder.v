(** Giusti (2003), Theorem 3.8, p. 93. Hölder's inequality on
    a ball multiplies the gradient Lp norm by the volume to the
    conjugate reciprocal exponent. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import RealPower RealNormUP NormMetric ConjugateExponents LpConjugatePair MeasureUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence FiniteMeasureBoundedNorm
  MeasurableFunctionUP MeasurableTotalBasic SummableRealFunctionUP PartialFunctionBasic
  PartialNormPower TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarPairing
  TotalLpPairingBound.
From GT2001 Require Import PotentialLpHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevMorreyVolumeHolder.
Variables (R : realType) (E : choiceType).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation lp p := (finite_total_scalar_lp_norm mu p%:E).
Local Notation LP p := (total_scalar_lp mu p%:E).
Variable p : R.
Hypothesis hp : 1 < p.
Local Notation q := (finite_conjugate_exponent p).

Theorem giusti_3_8_holder_against_constant_one (g : E -> R) v :
  0 <= v -> mu setT=v%:E -> LP p g ->
  exists a, I g a /\ `|a| <= real_power v q^-1 * lp p g.
Proof.
move=> hv hMass hg.
have hq : 1 < q := finite_conjugate_exponent_strict hp.
have hPair : is_lp_conjugate_pair p%:E q%:E by left; exists p.
pose one (_ : E) := (1:R).
have hMeas : is_measure_measurable_function mu (total_scalar_function one).
  exact: (@measurable_total_constant R E (real_norm_metric_space (@scalar_absolute_value_norm R)) mu hm 1%R).
have hI0 := @finite_measure_constant_integral R E mu hm v 1 hMass.
have hI : I (fun x => real_power `|one x| q) v.
  rewrite -[v]mul1r.
  apply: (measure_integral_graph_equivalent _ hI0)=> x z.
  by rewrite !real_total_integrand_graph /one normr1 real_power_one_base.
have [hLp hNorm] := @gt_scalar_lp_of_power R E mu hm q one v (ltW hq) hv hMeas hI.
have [a [ha hA]] := @total_lp_pairing_integral_bound R E mu hm p%:E q%:E g one hPair hg hLp.
have e : (fun x => g x*one x) = g by apply: funext=> x; rewrite /one mulr1.
rewrite e in ha.
exists a; split=> //.
by rewrite mulrC -hNorm.
Qed.
End SobolevMorreyVolumeHolder.
