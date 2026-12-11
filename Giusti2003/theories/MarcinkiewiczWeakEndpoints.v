(** Giusti (2003), Theorems 2.12 and 2.13, (2.39), (2.43),
    (2.45) and (2.46), pp. 63–65.
    The moments of the two scalar cuts are the endpoint power integrals of
    the original vector fields. Rewrite the weak estimates at sigma/(2Q). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP RealMetricBackground
  RealPower RealPowerDivision RealPowerContinuity SummableRealFunctionUP
  ExtendedRealOrderTopology.
From Giusti2003 Require Import MarcinkiewiczLevelSplit MarcinkiewiczPieceFubini
  MarcinkiewiczPieceMoments.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma giusti_marcinkiewicz_weak_coefficient (R : realType) (Q A q t : R) :
  0 < Q -> 0 <= A -> 0 < t ->
  real_power A q / real_power (t/(2*Q)) q =
  real_power (2*Q*A) q * real_power t (-q).
Proof.
move=> hQ hA ht.
have h2Q : 0 < 2*Q by rewrite mulr_gt0 ?ltr0n.
rewrite (@real_power_division R t (2*Q) q (ltW ht) h2Q).
rewrite invfM invrK (@real_power_product R (2*Q) A q (ltW h2Q) hA)
  (real_power_negative_exponent q ht).
ring.
Qed.

Section WeakEndpoints.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable u : X -> V.
Local Notation a := (fun x => (N (u x) : real_line_metric R)).
Hypothesis hA : is_measure_measurable_function mu (partial_function_total a).
Local Notation Int f c := (is_measure_integral mu (real_total_integrand f) c%:E).

Lemma giusti_2_12_strict_cut_is_upper_piece (t gamma q c : R) :
  0 < q ->
  giusti_marcinkiewicz_piece_moment mu a (giusti_marcinkiewicz_strict_cut gamma) q t = c%:E ->
  Int (fun x => real_power (N (giusti_marcinkiewicz_upper N u (gamma*t) x)) q) c.
Proof.
move=> hq hC.
have hc := @giusti_marcinkiewicz_piece_moment_integral R X mu hMu a hA
  (fun x => real_seminorm_nonnegative hN.1 (u x))
  (giusti_marcinkiewicz_strict_cut gamma) q t
  (@giusti_marcinkiewicz_strict_section R X mu hMu a hA gamma t).
rewrite hC in hc.
apply: (measure_integral_graph_equivalent _ hc)=> x z.
rewrite real_total_integrand_graph.
change ((giusti_marcinkiewicz_piece_value a (giusti_marcinkiewicz_strict_cut gamma) q t x)%:E = z
  <-> (real_power (N (giusti_marcinkiewicz_upper N u (gamma*t) x)) q)%:E = z).
rewrite /giusti_marcinkiewicz_piece_value /giusti_marcinkiewicz_strict_cut
  /giusti_marcinkiewicz_upper.
by case: ifP=> // _; rewrite (real_seminorm_zero hN.1) real_power_zero_base ?gt_eqF.
Qed.

Lemma giusti_2_13_closed_cut_is_lower_piece (t gamma q c : R) :
  0 < q ->
  giusti_marcinkiewicz_piece_moment mu a (giusti_marcinkiewicz_closed_cut gamma) q t = c%:E ->
  Int (fun x => real_power (N (giusti_marcinkiewicz_lower N u (gamma*t) x)) q) c.
Proof.
move=> hq hC.
have hc := @giusti_marcinkiewicz_piece_moment_integral R X mu hMu a hA
  (fun x => real_seminorm_nonnegative hN.1 (u x))
  (giusti_marcinkiewicz_closed_cut gamma) q t
  (@giusti_marcinkiewicz_closed_section R X mu hMu a hA gamma t).
rewrite hC in hc.
apply: (measure_integral_graph_equivalent _ hc)=> x z.
rewrite real_total_integrand_graph.
change ((giusti_marcinkiewicz_piece_value a (giusti_marcinkiewicz_closed_cut gamma) q t x)%:E = z
  <-> (real_power (N (giusti_marcinkiewicz_lower N u (gamma*t) x)) q)%:E = z).
rewrite /giusti_marcinkiewicz_piece_value /giusti_marcinkiewicz_closed_cut
  /giusti_marcinkiewicz_lower leNgt.
by case: (gamma*t < N (u x)); rewrite /= ?(real_seminorm_zero hN.1) ?real_power_zero_base ?gt_eqF.
Qed.
End WeakEndpoints.
