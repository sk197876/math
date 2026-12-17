(** Federer (1969), 4.5.9(31), pp. 504–505. Integrate the
    characteristic-function isoperimetric inequality over
    superlevels. Hölder against u^(q-1) gives a finite integral
    proof of the same sharp Sobolev constant for a smooth cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import RealNormUP NormMetric RealPower RealPowerSuccessor MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralComparison MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealArithmetic MeasurableFunctionUP MeasureLpNorm TotalScalarLpUP
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci PartialZeroExtension
  CountablyMeasurableUP ProductMeasure PartialProductSections ParameterizedIntegral ParameterizedIntegralLaws
  LebesgueScalarMeasure ExtendedRealOrderTopology TotalScalarCutoff SubgraphWeightedLayerIntegral MeasureHolderFiniteSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphSuperlevelSobolev.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Variables q p : R.
Hypotheses (hq : 1<q) (hp : 1<=p) (hpq : p^-1+q^-1 = 1).
Variable u : X -> R.
Hypothesis hu : forall x, 0<=u x.
Local Notation v := (fun x => real_power (u x) (q-1)).
Local Notation Layer t := [set x : X | 0<t /\ t<u x].
Local Notation F := (real_total_integrand (fun p : X*R => total_scalar_cutoff (Layer p.2) v p.1)).
Hypothesis hF : is_countably_measure_measurable_function (product_measure hm hL)
  (0 : extended_real_line R) F.
Hypothesis hSets : forall t, measure_measurable mu (Layer t) /\ (mu (Layer t) < +oo)%E.
Variables I D c : R.
Hypotheses (hI0 : 0<=I) (hD : 0<=D) (hc : 0<=c).
Hypothesis hI : is_measure_integral mu (real_total_integrand (fun x => real_power (u x) q)) I%:E.
Hypothesis hV : @is_measure_measurable_function R X (real_norm_metric_space (@scalar_absolute_value_norm R))
  mu (total_scalar_function v).
Hypothesis hVN : @measure_lp_norm R X R^o mu (fun x : R^o => `|x|) p (total_scalar_function v) =
  (real_power I p^-1)%:E.
Variable perimeter : R -> R.
Hypothesis hArea : is_measure_integral L (real_total_integrand perimeter) D%:E.
Hypothesis hIso : measure_almost_everywhere L
  [set t | real_power (fine (mu (Layer t))) q^-1 <= c*perimeter t].

(** Source for [subgraph_superlevel_sobolev]: the last step
    of Federer 4.5.9(31), p. 505. The geometric constant c is
    retained through the integration over superlevels. *)
Theorem subgraph_superlevel_sobolev : real_power I q^-1 <= c*D.
Proof.
have hq0 : 0<q := lt_trans ltr01 hq.
case: (eqVneq I 0)=> [e0|hNe].
  by rewrite e0 real_power_zero_base ?invr_eq0 ?gt_eqF // mulr_ge0.
have hIp : 0<I by rewrite lt0r hI0 hNe.
pose a := real_power I p^-1.
have ha : 0<a := real_power_strictly_positive _ hIp.
have eU x : u x * v x = real_power (u x) q.
  case: (eqVneq (u x) 0)=> [e0|hX].
    by rewrite e0 mul0r real_power_zero_base ?gt_eqF.
  have hUx : 0<u x by rewrite lt0r (hu x) hX.
  by rewrite -{1}(real_power_one_exponent (hu x)) -real_power_add_exponents_positive // addrC subrK.
have hUV : is_measure_integral mu (real_total_integrand (fun x => u x*v x)) I%:E.
  apply: (measure_integral_graph_equivalent _ hI)=> x z.
  by rewrite !real_total_integrand_graph eU.
have hLay := @subgraph_weighted_layer_integral R X mu hm u v hu (fun x => real_power_nonnegative _ _)
  hF I%:E hUV.
have hRight := @real_total_integral_scale R R L hL perimeter D (a*c) hArea.
have hBound : (I%:E <= (a*c*D)%:E)%E.
  apply: (@measure_integral_monotone R R L hL _ _ _ _ hLay hRight).
  apply: (@measure_almost_everywhere_mono R R L hL _ _ _ hIso)=> t ht.
  have [hSet hFin] := hSets t.
  pose b := fine (mu (Layer t)).
  have hBn : (mu (Layer t) \is a fin_num)%E.
    by rewrite (ge0_fin_numE (measure_nonnegative hm (Layer t))).
  have [w [hW hWBound]] := @measure_holder_on_finite_set R X mu hm p q a b v (Layer t)
    hp (ltW hq) hpq hSet (esym (fineK hBn)) hV hVN.
  exists w%:E, (a*c*perimeter t)%:E; split.
  - rewrite parameterized_integral_specification.
    apply: (measure_integral_graph_equivalent _ hW)=> x z.
    exact: total_scalar_cutoff_integrand_graph.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin.
  apply: le_trans (ler_norm w) (le_trans hWBound _).
  rewrite -mulrA.
  exact: (ler_wpM2l (ltW ha) ht).
have eI : I = a * real_power I q^-1.
  by rewrite /a -real_power_add_exponents_positive // hpq real_power_one_exponent ?ltW.
rewrite eI lee_fin -mulrA (ler_pM2l ha) in hBound.
exact hBound.
Qed.
End SubgraphSuperlevelSobolev.
