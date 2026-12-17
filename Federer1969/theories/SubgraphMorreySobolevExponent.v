(** Federer (1969), 4.5.15, pp. 510–511. In dimension
    at least two the earlier finite-exponent Sobolev
    estimate supplies the height in the supercritical
    power space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal lra ring.
From Federer Require Import RealNormUP NormMetric RealPower RealPowerExponentOrder
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureIntegralBounds MeasureNonnegativeLowerIntegral
  MeasureAlmostUP MeasureAlmostBasic MeasureAbsoluteSummability
  MeasureFiniteCharacteristicIntegral CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasurableNormPower MeasurableGraphEquivalence SummableRealFunctionUP SummableRealArithmetic
  RealTotalCharacteristicBounds TotalScalarLpUP PartialNormPower PartialFunctionUP
  PartialExtendedOrderLoci PartialAbsolutePartsGraph SubgraphMorreyPowerIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_morrey_sobolev_exponent]:
    choosing the exponent in the first estimate
    of Federer 4.5.15, p. 510, so its conjugate
    Sobolev exponent is p on p. 511. *)
Lemma subgraph_morrey_sobolev_exponent (R : realType) (n p : R) :
  2 <= n -> n < p ->
  let s : R := n * p * (n+p)^-1 in
  1 < s /\ s < n /\ s < p /\ n * s * (n-s)^-1 = p.
Proof.
move=> hn hp s.
have hn0 : 0 < n by lra.
have hp0 : 0 < p := lt_trans hn0 hp.
have hnp : 0 < n+p := addr_gt0 hn0 hp0.
have hs1 : 1 < s.
  rewrite /s ltr_pdivlMr // mul1r.
  have h : (p * (n - 1) - n = n * p - (n+p))%R by ring.
  have h1 : 1 <= n-1 by lra.
  have h2 : p*1 <= p*(n-1) := ler_wpM2l (ltW hp0) h1.
  rewrite mulr1 in h2.
  by rewrite -subr_gt0 -h subr_gt0; exact: (lt_le_trans hp h2).
have hsn : s < n.
  have hN2 := mulr_gt0 hn0 hn0.
  rewrite /s ltr_pdivrMr //; nra.
have hsp : s < p.
  have hP2 := mulr_gt0 hp0 hp0.
  rewrite /s ltr_pdivrMr //; nra.
split; first exact hs1.
split; first exact hsn.
split; first exact hsp.
have hd : 0 < n-s by rewrite subr_gt0.
have hDen : s * (n+p) = n * p.
  by rewrite /s -mulrA mulVf ?gt_eqF // mulr1.
have e : (n * s = p * (n-s))%R.
  have h : (n * s+s * p = n * p)%R by rewrite [n * s]mulrC -mulrDr hDen.
  by rewrite mulrBr [p * n]mulrC [p * s]mulrC -h addrK.
by rewrite e -mulrA mulfV ?gt_eqF // mulr1.
Qed.

(** Source for [subgraph_morrey_supported_lower_power]:
    compact support in Federer 4.5.15, p. 510,
    allows the lower Sobolev exponent for the
    gradient. Apply the integral domination law
    of 2.4.4(6), p. 82, to the characteristic
    function of the carrier plus the p-power. *)
Lemma subgraph_morrey_supported_lower_power
    (R : realType) (X : choiceType) (mu : set X -> \bar R) (hm : is_measure mu)
    (K : set X) (V s p : R) (g : X -> R) :
  measure_measurable mu K -> mu K = V%:E ->
  0 < s -> s <= p -> (forall x, 0 <= g x) ->
  (forall x, ~ K x -> g x = 0) -> total_scalar_lp mu p%:E g ->
  exists d : R, 0 <= d /\
    is_measure_integral mu (real_total_integrand (fun x => real_power (g x) s)) d%:E.
Proof.
move=> hK hV hs hsp hg hOff hLp.
have [D [_ hD]] := @subgraph_morrey_power_integral_of_lp R X mu hm p g hg hLp.
pose c := @CharacteristicFunction.value R X K.
have hc := @CharacteristicFunction.laws R X K.
have hC := @measure_positive_characteristic_integral R X mu hm K c 1 hc hK ltr01.
change (is_measure_integral mu (real_total_integrand (fun x => 1*c x))
  (1%:E*mu K)%E) in hC.
have eC : (fun x => 1*c x) = c by apply: funext=> x; rewrite mul1r.
rewrite eC mul1e hV in hC.
pose F x := real_power (g x) s.
pose H x := c x+real_power (g x) p.
have hMajor : is_measure_integral mu (real_total_integrand H) (V+D)%:E :=
  @real_total_integral_add R X mu hm _ _ V D hC hD.
pose I := partial_norm_power (fun z : R => `|z|) s (total_scalar_function g).
have hI := @measurable_norm_positive_power R X R^o (fun z : R => `|z|)
  (@scalar_absolute_value_norm R) mu hm s (total_scalar_function g) hs hLp.2.1.
have hFgraph x z : partial_function_graph I x z <->
    partial_function_graph (real_total_integrand F) x z.
  rewrite real_total_integrand_graph.
  split.
  - move=> [a [ha hz]]; have e : g x = a := ha.
    by rewrite -e (ger0_norm (hg x)) in hz.
  - move=> hz; exists (g x); split; first reflexivity.
    by rewrite (ger0_norm (hg x)).
have hFmeas := measurable_function_graph_equivalent hFgraph hI.
have hDom : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand F)) (real_total_integrand H)).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
  have hFx := real_power_nonnegative (g x) s.
  exists (F x)%:E,(H x)%:E; split.
    exists (F x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin (ger0_norm hFx).
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin /H /c; case: (pselect (K x))=> hx.
  - rewrite (characteristic_on_set hc hx).
    case: (leP (g x) 1)=> hX.
    + have hOne := @real_power_monotone R (g x) 1 s (hg x) hX hs.
      rewrite real_power_one_base in hOne.
      apply: (le_trans hOne); by rewrite lerDl real_power_nonnegative.
    + have hPower := real_power_exponent_order_above_one (ltW hX) hsp.
      apply: (le_trans hPower); by rewrite lerDr ler01.
  - have hp := lt_le_trans hs hsp.
    by rewrite (characteristic_off_set hc hx) /F (hOff x hx) add0r
      !real_power_zero_base ?gt_eqF.
have [d hInt] := (@measure_dominated_summable R X mu hm _ _ hFmeas
  (ex_intro _ (V+D) hMajor) hDom).1.
have h0 := @measure_lower_integral_nonnegative R X mu hm _
  (@real_total_nonnegative_almost R X mu hm F (fun x => real_power_nonnegative _ _)).
have e := measure_lower_integral_unique (measure_lower_integral_specification mu _) hInt.2.2.
rewrite e lee_fin in h0.
by exists d.
Qed.
