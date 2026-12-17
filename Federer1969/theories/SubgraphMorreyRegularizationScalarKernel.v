(** Federer (1969), 4.5.15, pp. 510–511. A positive
    regularisation kernel of integral one preserves
    the global upper bound of a finite power integral.
    The proof uses the probability form of Hölder
    and the two orders of integration. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normed_module.
From Federer Require Import RealNormUP NormMetric RealMetricBackground RealPower
  RealPowerContinuity RealPowerSuccessor PartialFunctionUP PartialFunctionBasic
  ExtendedRealOrderTopology PartialAbsolutePartsGraph PartialExtendedOrderLoci PartialDensityProduct
  MeasureUP MeasureBasic MeasureSplit MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureNonnegativeLowerIntegral
  MeasureAbsoluteSummability MeasureDensity MeasureDensityUP MeasureChangeOfDensity DensityCharacteristicIntegral
  RealFiniteDensityIntegral MeasureSubsetIntegral MeasureLpNorm PartialZeroExtension
  PartialNormPower MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  SummableRealNormed TotalScalarLpUP TotalScalarMeasurability ScalarCountableEmbedding
  RealTotalCharacteristicBounds CountablyMeasurableUP ProductMeasureUP ProductMeasure
  TotalNonnegativeProductIntegral MeasureHolderFiniteSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyRegularizationScalarKernel.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.

(** Source for [subgraph_morrey_bounded_weight_summable]:
    the finite integral of a smoothing row in Federer
    4.1.2, p. 347, by summable domination in 2.4.4(6),
    (7), p. 82. *)
Local Lemma subgraph_morrey_bounded_weight_summable (k a : X -> R) (C : R) :
  (forall x, 0 <= k x <= C) ->
  is_measure_measurable_function mu (real_total_integrand k) ->
  is_measure_summable mu (real_total_integrand a) ->
  is_measure_summable mu (real_total_integrand (fun x => k x*a x)).
Proof.
move=> hK hKm hA.
have [b hb] := @summable_real_absolute R X mu hm a hA.
have [z hz] := hA.
have hk := real_integrand_measurable_scalar_norm hm hKm.
have ha := real_integrand_measurable_scalar_norm hm hz.1.
have hMul : continuous (fun t : real_line_metric R * real_line_metric R =>
    (t.1*t.2 : real_line_metric R)).
  change (continuous (fun t : R^o * R^o => t.1*t.2)).
  move=> t; exact: (cvgM cvg_fst cvg_snd).
have hMeas := @total_scalar_continuous_binary_operation R X mu hm k a
  (fun t => t.1*t.2) hMul hk ha.
have hI := scalar_real_integrand_measurable hm hMeas.
have hBound := @real_total_integral_scale R X mu hm (fun x => `|a x|) b C hb.
have hDom : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (fun x => k x*a x)))
    (real_total_integrand (fun x => C*`|a x|))).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> x _.
  have [h0 hC] := andP (hK x).
  exists (`|k x*a x|)%:E,(C*`|a x|)%:E; split.
    exists (k x*a x)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin normrM (ger0_norm h0).
  exact: (ler_wpM2r (normr_ge0 _) hC).
exact: (@measure_dominated_summable R X mu hm _ _ hI
  (ex_intro _ (C*b) hBound) hDom).1.
Qed.

(** Source for [subgraph_morrey_kernel_probability]:
    the positive unit-integral smoothing row of
    Federer 4.1.2, pp. 346–347, is a probability
    density by the change-of-density formula
    of 2.4.10, p. 85. *)
Local Lemma subgraph_morrey_kernel_probability (k : X -> R) :
  (forall x, 0 <= k x) ->
  is_measure_integral mu (real_total_integrand k) (1:R)%:E ->
  measure_with_density mu (real_total_integrand k) setT = (1:R)%:E.
Proof.
move=> hk hi.
have h := @measurable_density_subset_integral R X mu _ hm _ setT
  (measure_with_density_laws mu _) (@real_total_nonnegative_almost R X mu hm k hk)
  hi.1 (measure_measurable_whole hm).
apply: (measure_integral_unique h).
apply: (measure_integral_graph_equivalent _ hi)=> x z.
rewrite partial_function_zero_extension_graph; split.
- by move=> hz; left; split.
- by move=> [[_ hz]|[hNot _]]; [exact hz|exact: False_ind _ (hNot Logic.I)].
Qed.

(** Source for [subgraph_morrey_kernel_probability_power]:
    Hölder on the probability measure with smoothing
    density, by Federer 2.4.14, p. 88, in the
    regularisation step of 4.5.15, p. 511. *)
Local Lemma subgraph_morrey_kernel_probability_power (k a : X -> R) (p u v : R) :
  1 <= p -> (forall x, 0 <= k x) -> (forall x, 0 <= a x) ->
  is_measure_integral mu (real_total_integrand k) (1:R)%:E ->
  is_measure_measurable_function mu (real_total_integrand a) ->
  is_measure_measurable_function mu (real_total_integrand (fun x => real_power (a x) p)) ->
  is_measure_integral mu (real_total_integrand (fun x => k x*a x)) u%:E ->
  is_measure_integral mu (real_total_integrand (fun x => k x*real_power (a x) p)) v%:E ->
  0 <= u /\ 0 <= v /\ real_power u p <= v.
Proof.
move=> hp hk ha hK hAsm hPsm hU hV.
have h0 (f : X -> R) (r : R) :
    (forall x, 0 <= f x) -> is_measure_integral mu (real_total_integrand f) r%:E -> 0 <= r.
  move=> hF hFi.
  have h := @measure_lower_integral_nonnegative R X mu hm _
    (@real_total_nonnegative_almost R X mu hm f hF).
  have ex := measure_lower_integral_unique (measure_lower_integral_specification mu _) hFi.2.2.
  by rewrite ex lee_fin in h.
have hu := @h0 (fun x => k x*a x) u (fun x => mulr_ge0 (hk x) (ha x)) hU.
have hv := @h0 (fun x => k x*real_power (a x) p) v
  (fun x => mulr_ge0 (hk x) (real_power_nonnegative _ _)) hV.
split; first exact hu.
split; first exact hv.
case: (eqVneq p 1)=> [ep|hpN].
  have e : (fun x => k x*real_power (a x) p) = (fun x => k x*a x).
    by apply: funext=> x; rewrite ep real_power_one_exponent ?ha.
  rewrite e in hV.
  have eUV := EFin_inj (measure_integral_unique hU hV).
  by rewrite ep real_power_one_exponent // eUV.
have hp1 : 1 < p by rewrite lt_neqAle eq_sym hpN hp.
have hp0 : 0 < p := lt_trans ltr01 hp1.
pose nu := measure_with_density mu (real_total_integrand k).
have hKpos := @real_total_nonnegative_almost R X mu hm k hk.
have hNu := measure_with_density_is_measure hm hKpos.
have hDensity := measure_with_density_laws mu (real_total_integrand k).
have hProb := subgraph_morrey_kernel_probability hk hK.
have hChange (f : X -> R) r :
    is_measure_measurable_function mu (real_total_integrand f) ->
    is_measure_integral mu (real_total_integrand (fun x => k x*f x)) r%:E ->
    is_measure_integral nu (real_total_integrand f) r%:E.
  move=> hF hI.
  have eF : (fun x => k x*f x) = (fun x => f x*k x) by apply: funext=> x; rewrite mulrC.
  apply: (@real_finite_density_integral_iff R X mu nu hm k f hDensity hK.1 hKpos hF r%:E).2.
  by rewrite -eF.
have hA := hChange a u hAsm hU.
have hP := hChange (fun x => real_power (a x) p) v hPsm hV.
have hAM := real_integrand_measurable_scalar_norm hNu hA.1.
have hAP : is_measure_integral nu
    (partial_norm_power (fun z : R => `|z|) p (total_scalar_function a)) v%:E.
  apply: (measure_integral_graph_equivalent _ hP)=> x z.
  rewrite real_total_integrand_graph; split.
  - move=> hz; exists (a x); split; first reflexivity.
    by rewrite (ger0_norm (ha x)).
  - move=> [b [hb hz]]; have e : a x=b := hb.
    by rewrite -e (ger0_norm (ha x)) in hz.
have hNorm := @measure_lp_norm_of_integral R X R^o (fun z : R => `|z|)
  (@scalar_absolute_value_norm R) nu p (total_scalar_function a) v%:E hNu hp hAM hAP.
pose b := 1-p^-1.
pose q := b^-1.
have hb : 0 < b by rewrite /b subr_gt0 invf_lt1.
have hb1 : b<=1 by rewrite /b lerBlDr lerDl invr_ge0; exact: ltW hp0.
have hq : 1<=q by rewrite /q -div1r (ler_pdivlMr _ _ hb) mul1r.
have hpq : p^-1 + q^-1 = 1 by rewrite /q /b invrK addrC subrK.
have [c [hC hLe]] := @measure_holder_on_finite_set R X nu hNu p q
  (real_power v p^-1) 1 a setT hp hq hpq (measure_measurable_whole hNu) hProb hAM hNorm.
have eC : is_measure_integral nu (real_total_integrand a) c%:E.
  apply: (measure_integral_graph_equivalent _ hC)=> x z.
  exact: (@partial_function_zero_extension_on _ _ 0%E setT (real_total_integrand a) x z Logic.I).
have eU := EFin_inj (measure_integral_unique eC hA).
rewrite real_power_one_base mulr1 eU (ger0_norm hu) in hLe.
have hPow := @real_power_monotone R u (real_power v p^-1) p hu hLe hp0.
by rewrite (@real_power_inverse_power R v p hv hp0) in hPow.
Qed.

(** Source for [subgraph_morrey_scalar_kernel_contracts]:
    the regularisation of Federer 4.5.15, pp. 510–511,
    with the unit-integral kernel of 4.1.2, p. 346.
    The probability inequality and Fubini in
    2.6.2(4), pp. 115–117, preserve the power bound. *)
Theorem subgraph_morrey_scalar_kernel_contracts
    (k : X * X -> R) (C p D : R) (a : X -> R) :
  1 <= p -> (forall xy, 0 <= k xy <= C) -> (forall y, 0 <= a y) ->
  (forall x, is_measure_integral mu (real_total_integrand (fun y => k (x,y))) (1:R)%:E) ->
  (forall y, is_measure_integral mu (real_total_integrand (fun x => k (x,y))) (1:R)%:E) ->
  is_measure_summable mu (real_total_integrand a) ->
  is_measure_integral mu (real_total_integrand (fun y => real_power (a y) p)) D%:E ->
  measure_countably_measurable (product_measure hm hm) setT ->
  is_measure_measurable_function (product_measure hm hm)
    (partial_function_total (fun xy => (k xy*real_power (a xy.2) p)%R%:E :
      extended_real_line R)) ->
  exists U V : X -> R,
    (forall x, is_measure_integral mu (real_total_integrand (fun y => k (x,y)*a y)) (U x)%:E /\
      is_measure_integral mu (real_total_integrand (fun y => k (x,y)*real_power (a y) p)) (V x)%:E /\
      real_power (U x) p <= V x) /\
    is_measure_integral mu (real_total_integrand V) D%:E.
Proof.
move=> hp hk ha hRows hCols hA hD hCount hJoint.
have hP : is_measure_summable mu (real_total_integrand (fun y => real_power (a y) p)).
  by exists D.
have hU x := subgraph_morrey_bounded_weight_summable (fun y => hk (x,y)) (hRows x).1 hA.
have hV x := subgraph_morrey_bounded_weight_summable (fun y => hk (x,y)) (hRows x).1 hP.
have [U hUval] := choice hU.
have [V hVval] := choice hV.
have [a0 ha0] := hA.
exists U,V; split.
- move=> x; split; first exact: hUval.
  split; first exact: hVval.
  have h := @subgraph_morrey_kernel_probability_power (fun y => k (x,y)) a p (U x) (V x)
    hp (fun y => (andP (hk (x,y))).1) ha (hRows x) ha0.1 hD.1 (hUval x) (hVval x).
  exact: h.2.2.
pose B xy := ((k xy*real_power (a xy.2) p)%R%:E : extended_real_line R).
have hB xy : (0 <= B xy)%E.
  by rewrite lee_fin; exact: mulr_ge0 (andP (hk xy)).1 (real_power_nonnegative _ _).
have hY y : is_measure_integral mu (partial_function_total (fun x => B (x,y)))
    (real_power (a y) p)%:E.
  have hi := @real_total_integral_scale R X mu hm (fun x => k (x,y)) 1
    (real_power (a y) p) (hCols y).
  rewrite mulr1 in hi.
  apply: (measure_integral_graph_equivalent _ hi)=> x z.
  by rewrite real_total_integrand_graph /B /= mulrC.
have hX x : is_measure_integral mu (partial_function_total (fun y => B (x,y))) (V x)%:E.
  apply: (measure_integral_graph_equivalent _ (hVval x))=> y z.
  by rewrite real_total_integrand_graph.
have hDy := @total_nonnegative_product_sections R X X mu mu hm hm B
  (fun y => (real_power (a y) p)%:E) hCount hB hJoint hY.
have hDx := @total_nonnegative_product_vertical_sections R X X mu mu hm hm B
  (fun x => (V x)%:E) hCount hB hJoint hX.
have hDy' : is_measure_integral mu (real_total_integrand (fun y => real_power (a y) p))
    (measure_lower_integral (product_measure hm hm) (partial_function_total B)).
  apply: (measure_integral_graph_equivalent _ hDy)=> y z.
  by rewrite real_total_integrand_graph.
have ev := measure_integral_unique hDy' hD.
rewrite ev in hDx.
apply: (measure_integral_graph_equivalent _ hDx)=> x z.
by rewrite real_total_integrand_graph.
Qed.
End SubgraphMorreyRegularizationScalarKernel.
