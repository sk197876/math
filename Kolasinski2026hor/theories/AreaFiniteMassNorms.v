(** MK2, Lemma 7.6. Use Hölder's inequality and the
    pointwise boundary gradient bound with the actual ball volume. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureIntegralAbsolute
  MeasureIntegralComparison PartialFunctionUP PartialAbsolutePartsGraph PartialExtendedOrderLoci
  SummableRealFunctionUP FiniteMeasureBoundedNorm FiniteLpLowerLimitFiniteness
  TotalLoneSummability TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  ConjugateExponents RealPower RealPowerHalfNatural RealPowerContinuity.
From GT2001 Require Import SobolevLonePassage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteMassNorms.
Variables (R : realType) (T : choiceType) (mu : set T -> \bar R).
Hypothesis hm : is_measure mu.
Variable mass : R.
Hypotheses (hMass : 0 < mass) (hMu : mu setT=mass%:E).
Local Notation L p := (total_scalar_lp mu p%:E).
Local Notation N p := (finite_total_scalar_lp_norm mu p%:E).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma mk2_7_6_finite_mass_l1_l2 (f : T -> R) : L (2:R) f ->
  L (1:R) f /\ N (1:R) f <= Num.sqrt mass*N (2:R) f /\
  forall a, I f a -> `|a| <= Num.sqrt mass*N (2:R) f.
Proof.
move=> hf.
have hl := @gt_7_5_finite_mass_lone R T mu hm 2 (ltr1n R 2) mass f (ltW hMass) hMu hf.
have [a [ha hb]] := @gt_7_5_finite_mass_lone_bound R T mu hm 2 (ltr1n R 2) mass f (ltW hMass) hMu hf.
have eP : finite_conjugate_exponent (2:R) = 2.
  rewrite /finite_conjugate_exponent.
  have e : (2:R)-1 = 1 by ring.
  by rewrite e invr1 mulr1.
rewrite eP -[(2:R)^-1]mul1r real_power_positive_square_root // in hb.
split; first exact hl.
split.
- have he := @total_lone_norm_from_absolute_integral R T mu hm f a hl.2.1 ha.
  have hn := EFin_inj (etrans (@finite_total_scalar_lp_norm_exact R T mu hm (1:R)%:E f hl) he).
  rewrite hn; exact: le_trans (ler_norm _) hb.
move=> b hB.
have [q [hq hQ]] := @measure_integral_absolute_bound R T mu hm _ _ hB.
have ha' : is_measure_integral mu (partial_extended_function_absolute_value (real_total_integrand f)) a%:E.
  apply: (measure_integral_graph_equivalent _ ha)=> x z.
  rewrite real_total_integrand_graph; split.
  - move=> hz; exists (f x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  move=> [y [hy hz]]; move: hy; rewrite real_total_integrand_graph=> hy.
  by rewrite -hy abse_EFin in hz.
rewrite (measure_integral_unique hq ha') abse_EFin lee_fin in hQ.
exact: le_trans hQ (le_trans (ler_norm _) hb).
Qed.

Lemma mk2_7_6_finite_mass_essential_l2 (f : T -> R) C :
  L (2:R) f -> (forall x, 0 <= f x) -> 0 <= C ->
  measure_almost_everywhere mu [set x | f x <= C] -> N (2:R) f <= C*Num.sqrt mass.
Proof.
move=> hf hf0 hC hA.
have hN : 0 <= N (2:R) f := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm _) hf.
have hi := @nonnegative_total_lp_power_integral R T mu hm 2 f hf hf0.
rewrite (real_power_two hN) in hi.
have hb : I (fun x => (f x)^+2) ((N (2:R) f)^+2).
  apply: (measure_integral_graph_equivalent _ hi)=> x z.
  rewrite real_total_integrand_graph.
  change ((real_power (f x) 2)%:E=z <-> ((f x)^+2)%:E=z).
  by rewrite real_power_two ?hf0.
have hC' : I (fun _ : T => C^+2) (C^+2*mass).
  apply: (measure_integral_graph_equivalent _ (@finite_measure_constant_integral R T mu hm mass (C^+2) hMu))=> x z.
  by rewrite real_total_integrand_graph.
have hDom : measure_almost_everywhere mu (partial_extended_le_locus
    (real_total_integrand (fun x => (f x)^+2)) (real_total_integrand (fun _ : T => C^+2))).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hA)=> x hx.
  exists ((f x)^+2)%:E,(C^+2)%:E; split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  by rewrite lee_fin (ler_sqr (hf0 x) hC).
have h := @measure_integral_monotone R T mu hm _ _ _ _ hb hC' hDom.
move: h; rewrite lee_fin -{1}(sqr_sqrtr (ltW hMass)) -exprMn (ler_sqr hN (mulr_ge0 hC (sqrtr_ge0 _))).
exact id.
Qed.
End FiniteMassNorms.
