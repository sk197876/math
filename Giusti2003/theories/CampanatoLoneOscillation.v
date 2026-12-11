(** Giusti (2003), Definition 2.4, p. 48, and Theorem 2.14, p. 67.
    The integral of the oscillation about the vector mean is at most
    twice the integral of the vector length. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureLpNorm
  MeasureVectorIntegralUP MeasureVectorIntegralBound PartialFunctionBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  SummableRealFunctionUP SummableRealArithmetic FiniteMeasureBoundedNorm
  SeparableVectorLone MeasurableNormedBasic MeasurableNormedFunctionUP
  VectorDaniellPairingMeasurability.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CampanatoLoneOscillation.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation T := (real_norm_metric_space hN).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_2_14_vector_lone_oscillation (u : X -> V)
    (m b : R) (y : V) :
  0 < m -> mu setT = m%:E ->
  is_measure_vector_integral mu (partial_function_total (u : X -> T)) y ->
  Int (fun x => N (u x)) b ->
  let avg := m^-1 *: y in
  exists d : R, Int (fun x => N (u x-avg)) d /\ d <= 2*b.
Proof.
move=> hm0 hMass hU hb avg.
have huN := hU.1.2.1.
have hu := huN.1.
have hL := @total_vector_norm_integral R X V N hN mu hm u hu.
have hValue : measure_lp_norm mu N 1%R (partial_function_total (u : X -> T)) = b%:E.
  exact: (measure_integral_unique hL hb).
have hY := @measure_vector_integral_norm_bound R X V N hN mu hm _ y hU.
rewrite hValue lee_fin in hY.
have hMean : N avg * m <= b.
  rewrite /avg (real_seminorm_scale hN.1) ger0_norm; last by rewrite invr_ge0 ltW.
  by rewrite mulrAC mulVf ?mul1r // lt0r_neq0.
have hC := @finite_measure_constant_integral R X mu hm m (N avg) hMass.
have hConst : Int (fun _ : X => N avg) (N avg * m).
  apply: (measure_integral_graph_equivalent _ hC)=> x z.
  by rewrite real_total_integrand_graph.
have hAdd := @real_total_integral_add R X mu hm _ _ b (N avg * m) hb hConst.
have hAvg := @measurable_normed_total_constant R X V N hN mu hm avg.
have hOsc := (@total_vector_lone_distance_integral R X V N hN mu hm
  u (fun _:X => avg) huN hAvg).1.
have hDom x : `|N (u x-avg)| <= N (u x)+N avg.
  rewrite (ger0_norm (real_seminorm_nonnegative hN.1 _)).
  have h := real_seminorm_triangle hN.1 (u x) (-avg).
  by rewrite (real_seminorm_negate hN.1) in h.
have [d [hd hB]] := @real_total_dominated_integral R X mu hm _ _ _ hOsc hAdd hDom.
exists d; split=> //.
apply: le_trans (ler_norm _) _.
apply: le_trans hB _.
lra.
Qed.
End CampanatoLoneOscillation.
