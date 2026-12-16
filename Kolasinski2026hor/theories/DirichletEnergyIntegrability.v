(** MK2, Lemma 7.6. The modified area energy is summable for
    square-integrable gradients. Its positive quadratic lower
    bound supplies coercivity on the homogeneous Dirichlet class. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealNormUP NormMetric NormClassOneUP NormClassZeroTopology
  TopologicalBorel BorelFunctionBasic MeasurableFunctionUP MeasurableGraphEquivalence MeasurableTotalBasic ScalarNormExtendedEmbedding
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralComparison MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic SummableIncreasingLimits
  RealTotalCharacteristicBounds FiniteMeasureBoundedNorm VectorDaniellPairingMeasurability PartialFunctionUP PartialFunctionBasic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Integrability.
Variables (R : realType) (H : lmodType R).
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation NH := (real_norm_metric_space hN).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation ST := (real_norm_metric_space hNS).
Variable G : H -> R^o.
Variables c C : R.
Hypotheses (hc : 0 <= c) (hG0 : 0 <= G 0).
Hypotheses (hGc : norm_class_zero N NS setT G)
  (hBounds : forall v, c*(N v)^+2/2 <= G v-G 0 <= C*(N v)^+2/2).
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable mass : R.
Hypothesis hMass : mu setT=mass%:E.
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [mk2_7_6_autonomous_energy_integrable]: the energy
    minimized in the direct-method step of MK2 7.6. The upper and
    lower bounds integrate on the original Dirichlet domain. *)
Theorem mk2_7_6_autonomous_energy_integrable (U : X -> NH) q :
  is_measure_measurable_function mu (partial_function_total U) ->
  Int (fun x => (N (U x))^+2) q ->
  exists a : R, Int (fun x => G (U x)) a /\
    G 0*mass+c*q/2 <= a <= G 0*mass+C*q/2.
Proof.
move=> hU hQ.
have hG : continuous (fun v : NH => (G v : ST)).
  move=> v.
  exact: (@norm_class_zero_continuous_at R H R^o N NS hN hNS setT G v hGc I).
have hMeas := @measurable_total_borel_postcomposition R X NH ST mu hm U (fun v=> (G v:ST))
  hU (continuous_borel_function hG).
have hMG : is_measure_measurable_function mu (real_total_integrand (fun x=> G (U x))).
  have h := @measurable_scalar_extended_embedding R X mu hm _ hMeas.
  apply: (@measurable_function_graph_equivalent R X _ mu _ _ _ h)=> x z.
  by rewrite !real_total_integrand_graph.
pose b := G 0*mass.
have hB : Int (fun _ : X => G 0) b.
  have h := @finite_measure_constant_integral R X mu hm mass (G 0) hMass.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph.
pose V d x := G 0+(d/2)*(N (U x))^+2.
have hV d : Int (V d) (b+d*q/2).
  have hScale := @real_total_integral_scale R X mu hm (fun x => (N (U x))^+2)
    q (d/2) hQ.
  have h := @real_total_integral_add R X mu hm _ _ _ _ hB hScale.
  have he : b+d/2*q=b+d*q/2 by ring.
  by rewrite he in h.
have hPoint x : V c x <= G (U x) <= V C x.
  have [hLow hHigh] := andP (hBounds (U x)).
  have hL := lerD (lexx (G 0)) hLow.
  have hR := lerD (lexx (G 0)) hHigh.
  have e d : d/2*(N (U x))^+2 = d*(N (U x))^+2/2 by ring.
  have hAdd : G 0+(G (U x)-G 0) = G (U x) by rewrite addrC subrK.
  rewrite hAdd -(e c) in hL.
  rewrite hAdd -(e C) in hR.
  by apply/andP; split; [exact: hL|exact: hR].
have hPos x : 0 <= G (U x).
  apply: le_trans _ (andP (hPoint x)).1.
  exact: addr_ge0 hG0 (mulr_ge0 (divr_ge0 hc (ler0n R 2)) (sqr_ge0 _)).
have hDom x : `|G (U x)| <= V C x.
  by rewrite (ger0_norm (hPos x)); exact: (andP (hPoint x)).2.
have [a [ha _]] := @real_total_dominated_integral R X mu hm _ _ _ hMG (hV C) hDom.
exists a; split; first exact ha.
apply/andP; split.
- rewrite -lee_fin; apply: (@summable_total_integral_le_almost R X mu hm _ _ _ _ (hV c) ha).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ (measure_almost_everywhere_true hm))=> x _.
  exact: (andP (hPoint x)).1.
rewrite -lee_fin; apply: (@summable_total_integral_le_almost R X mu hm _ _ _ _ ha (hV C)).
apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ (measure_almost_everywhere_true hm))=> x _.
exact: (andP (hPoint x)).2.
Qed.
End Integrability.
