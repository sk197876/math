(** Giusti (2003), Theorem 2.14, p. 67.
    On the finite input cube the truncations of an L^p field, for p > s,
    both belong to the L^s domain of the original linear operator. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP MeasureUP MeasureIntegralUP MeasureFiniteClosure
  MeasureIntegralGraphEquivalence MeasurableGraphEquivalence MeasurableFunctionUP MeasurableTotalBasic
  MeasurableTotalCutoff PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  RealMetricBackground ExtendedRealOrderTopology MeasurableRealEmbedding ScalarRemainderMeasurability
  FiniteMeasureBoundedNorm VectorDaniellPairingMeasurability
  RealPower RealPowerExponentOrder.
From Giusti2003 Require Import JohnNirenbergCellMeans MarcinkiewiczMeasurableCuts
  MarcinkiewiczLevelSplit.
From Giusti2003 Require Import StampacchiaMomentMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteInput.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable m : R.
Hypothesis hMass : mu setT = m%:E.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation InP u p b := (Int (fun x => real_power (N (u x)) p) b).

Lemma giusti_2_14_finite_cut_moment (u : X -> V) (s p b : R) (A : set X) :
  0 < s -> s < p -> measure_measurable mu A -> InP u p b ->
  exists c : R, InP (giusti_jn_vector_cutoff A u) s c.
Proof.
move=> hs hsp hA hI.
pose g x := N (u x).
pose gS x := real_power (g x) s.
pose f x := if pselect (A x) then gS x else 0.
have hG0 x : 0 <= g x := real_seminorm_nonnegative hN.1 (u x).
have hp := lt_trans hs hsp.
have hG := @giusti_2_14_measurable_length_from_power R X mu hMu g p b hp hG0 hI.
have hGS : is_measure_measurable_function mu (partial_function_total (gS : X -> real_line_metric R)).
  have h := @giusti_marcinkiewicz_abs_power R X mu hMu g s hs hG.
  have <- : (fun x => (real_power `|g x| s : real_line_metric R)) = gS.
    apply: funext=> x; by rewrite (ger0_norm (hG0 x)).
  exact: h.
have hF := @measurable_total_cutoff R X (real_line_metric R) mu hMu A gS 0 hA hGS.
have hEmb := @measurable_total_real_embedding R X mu hMu f hF.
have hM := @finite_measure_constant_integral R X mu hMu m 1 hMass.
rewrite mul1r in hM.
have hOne : Int (fun _ : X => 1) m.
  apply: (measure_integral_graph_equivalent _ hM)=> x z.
  by rewrite real_total_integrand_graph.
have hAdd := @real_total_integral_add R X mu hMu _ _ _ _ hOne hI.
have hDom x : `|f x| <= 1 + real_power (g x) p.
  have hS0 := real_power_nonnegative (g x) s.
  have hP0 := real_power_nonnegative (g x) p.
  rewrite /f; case: (pselect (A x))=> hx; last by rewrite normr0 addr_ge0 ?ler01.
  rewrite (ger0_norm hS0).
  case: (leP (g x) 1)=> hG1.
  - have h := @real_power_monotone R (g x) 1 s (hG0 x) hG1 hs.
    rewrite real_power_one_base in h.
    apply: le_trans h _; by rewrite lerDl.
  have h := @real_power_exponent_order_above_one R (g x) s p (ltW hG1) (ltW hsp).
  apply: le_trans h _; by rewrite lerDr ler01.
have hF' : is_measure_measurable_function mu (real_total_integrand f).
  apply: (@measurable_function_graph_equivalent R X (extended_real_line R) mu _ _ _ hEmb)=> x z.
  by rewrite real_total_integrand_graph.
have [c [hc _]] := @real_total_dominated_integral R X mu hMu _ _ _ hF' hAdd hDom.
exists c.
have e : (fun x => real_power (N (giusti_jn_vector_cutoff A u x)) s) = f.
  apply: funext=> x; rewrite /f /giusti_jn_vector_cutoff.
  by case: (pselect (A x))=> hx; rewrite ?(real_seminorm_zero hN.1) ?real_power_zero_base ?lt0r_neq0.
by rewrite e.
Qed.

Theorem giusti_2_14_truncations_in_domain (u : X -> V) (s p b a : R) :
  0 < s -> s < p -> InP u p b ->
  (exists c : R, InP (giusti_marcinkiewicz_upper N u a) s c) /\
  (exists c : R, InP (giusti_marcinkiewicz_lower N u a) s c).
Proof.
move=> hs hsp hb.
pose A := [set x | a < N (u x)].
have hU := @giusti_2_14_measurable_length_from_power R X mu hMu (fun x => N (u x)) p b
  (lt_trans hs hsp) (fun x => real_seminorm_nonnegative hN.1 (u x)) hb.
have hA : measure_measurable mu A.
  exact: (@measurable_total_real_strict_comparison R X mu hMu (fun _ => a) _
    (@measurable_total_constant R X (real_line_metric R) mu hMu a) hU).
have e1 : giusti_jn_vector_cutoff A u = giusti_marcinkiewicz_upper N u a.
  apply: funext=> x.
  rewrite /giusti_jn_vector_cutoff /giusti_marcinkiewicz_upper.
  case: (pselect (A x))=> hX.
  - by rewrite hX.
  have hNx : ~~ (a < N (u x)) by apply/negP.
  by rewrite (negPf hNx).
have e2 : giusti_jn_vector_cutoff (~` A) u = giusti_marcinkiewicz_lower N u a.
  apply: funext=> x.
  rewrite /giusti_jn_vector_cutoff /giusti_marcinkiewicz_lower.
  case: (pselect ((~` A) x))=> hX.
  - have hNx : ~~ (a < N (u x)) by apply/negP.
    by rewrite (negPf hNx).
  have hAx : a < N (u x).
    change (A x).
    by case: (pselect (A x)).
  by rewrite hAx.
rewrite -e1 -e2; split.
- exact: (@giusti_2_14_finite_cut_moment u s p b A hs hsp hA hb).
exact (@giusti_2_14_finite_cut_moment u s p b (~` A) hs hsp
  (@measure_measurable_complement R X mu A hA) hb).
Qed.
End FiniteInput.
