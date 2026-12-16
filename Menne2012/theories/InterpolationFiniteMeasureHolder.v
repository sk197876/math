(** Menne (2012), proof of Lemma 6.3, p. 38. Hölder's inequality
    gives the finite-volume factor when reducing the integrability
    exponent of the gradient on a patch. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import RealNormUP NormMetric PartialFunctionUP PartialFunctionBasic PartialNormPower
  NormPowerScalar PartialNormProduct MeasureUP MeasurableFunctionUP MeasurableTotalBasic
  MeasureLpNorm MeasureConjugateNormPower MeasureRealLpMembership MeasureHolderNormProduct
  MeasureIntegralUP MeasureIntegralGraphEquivalence FiniteMeasureBoundedNorm SummableRealFunctionUP
  ExtendedPositivePower ConjugateExponents TotalScalarLpUP TotalScalarLpFiniteSeminorm MeasureExponentDomain
  RealPower RealPowerDivision.
From GT2001 Require Import PotentialLpHolder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationFiniteMeasureHolder.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Local Notation L p := (total_scalar_lp mu (p:R)%:E).
Local Notation N p := (finite_total_scalar_lp_norm mu (p:R)%:E).
Local Notation abs := (fun z : R^o => `|z|).
Local Notation S := (@scalar_absolute_value_norm R).

Theorem menne_6_3_finite_measure_holder (volume p q : R) (f : X -> R) :
  is_measure mu -> 0 < volume -> mu setT=volume%:E -> 1 <= p -> p < q -> L q f ->
  L p f /\ N p f <= real_power volume (p^-1-q^-1)*N q f.
Proof.
move=> measure_mu volume0 mass p1 pq Lq.
have p0 := lt_le_trans ltr01 p1.
have q0 := lt_trans p0 pq.
have q1 := le_trans p1 (ltW pq).
pose t := q/p.
have t1 : 1 < t by rewrite /t ltr_pdivlMr // mul1r.
pose s := finite_conjugate_exponent t.
have s1 : 1 < s := finite_conjugate_exponent_strict t1.
have s0 := lt_trans ltr01 s1.
have t0 := lt_trans ltr01 t1.
have conjugate : s^-1+t^-1 = 1 by rewrite addrC; exact: finite_conjugate_exponent_reciprocals.
have pt : p*t = q by rewrite /t mulrCA mulfV ?gt_eqF // mulr1.
pose a := N q f.
pose F := total_scalar_function f.
have exact_norm : measure_lp_norm mu abs q F = a%:E :=
  esym (@finite_total_scalar_lp_norm_exact R X mu measure_mu q%:E f Lq).
have [measured norm_power] := @measure_conjugate_norm_power R X R^o abs S mu measure_mu
  q t p a F q1 (ltW t1) p0 pt Lq.2.1 exact_norm.
pose one (_ : X) := (1:R).
have one_measured := @measurable_total_constant R X [the topologicalType of real_norm_metric_space S] mu measure_mu (1:R).
have one_integral : is_measure_integral mu (real_total_integrand (fun x => real_power `|one x| s)) volume%:E.
  have value := @finite_measure_constant_integral R X mu measure_mu volume (1:R) mass.
  rewrite mul1r in value.
  apply: (measure_integral_graph_equivalent _ value)=> x z.
  by rewrite !real_total_integrand_graph /one normr1 real_power_one_base.
have [one_lp one_norm] := @gt_scalar_lp_of_power R X mu measure_mu s one volume (ltW s1)
  (ltW volume0) one_measured one_integral.
have one_value : measure_lp_norm mu abs s (total_scalar_function one) = (real_power volume s^-1)%:E.
  by rewrite -one_norm; exact: esym (@finite_total_scalar_lp_norm_exact R X mu measure_mu s%:E one one_lp).
have [b [b0 [integral bound]]] := @measure_holder_finite_norms R X R^o R^o abs abs S S mu measure_mu
  s t (real_power volume s^-1) (real_power a p) (total_scalar_function one) (partial_scalar_norm_power abs p F)
  (ltW s1) (ltW t1) conjugate one_measured measured one_value norm_power.
have power_integral : is_measure_integral mu (partial_norm_power abs p F) b%:E.
  apply: (measure_integral_graph_equivalent _ integral)=> x z.
  rewrite (@partial_norm_product_graph R X R^o R^o abs abs S S).
  split.
  - move=> [a' [b' [ha' [[y [hy hyb']] eq]]]]; exists y; split=> //.
    by rewrite -(ha' : 1%R=a') -hyb' normr1 mul1r ger0_norm ?real_power_nonnegative in eq.
  move=> [y [hy yy]]; exists 1%R,(real_power `|y| p); split=> //; split.
  - by exists y.
  by rewrite normr1 mul1r ger0_norm ?real_power_nonnegative.
have p_value := @measure_lp_norm_of_integral R X R^o abs S mu p F b%:E measure_mu p1 Lq.2.1 power_integral.
change (measure_lp_norm mu abs p F = (real_power b p^-1)%:E) in p_value.
have Lp : L p f.
  apply: (@total_scalar_lp_finite_equivalence R X mu measure_mu p f).2.
  exact: (@measurable_real_finite_norm_lp R X mu measure_mu p _ F p1 Lq.2.1 p_value).
split=> //.
have a0 : 0 <= a by have H := @measure_lp_norm_nonnegative R X R^o abs S mu q F measure_mu q1 Lq.2.1;
  rewrite exact_norm lee_fin in H.
have inv_p0 : 0 < p^-1 by rewrite invr_gt0.
have inv_s0 : 0 < s^-1 by rewrite invr_gt0.
have root := @real_power_monotone R _ _ p^-1 b0 bound inv_p0.
rewrite (@real_power_product R (real_power volume s^-1) (real_power a p) p^-1
  (real_power_nonnegative _ _) (real_power_nonnegative _ _)) in root.
rewrite (@real_power_root_cancel R a p a0 p0)
  (@real_power_positive_iterate R volume s^-1 p^-1 (ltW volume0) inv_s0 inv_p0) in root.
have exponents : s^-1 * p^-1 = p^-1 - q^-1.
  have inverse_t : t^-1 = p*q^-1 by rewrite /t invfM invrK mulrC.
  have e : s^-1 = 1-t^-1 by rewrite -{1}conjugate addrK.
  rewrite e inverse_t; field; by rewrite ?(gt_eqF p0) ?(gt_eqF q0).
rewrite exponents in root.
by rewrite /finite_total_scalar_lp_norm /total_scalar_lp_norm /measure_exponent_norm p_value.
Qed.

End InterpolationFiniteMeasureHolder.
