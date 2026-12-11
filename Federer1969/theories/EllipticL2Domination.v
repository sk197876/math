(** Federer (1969), 5.2.3, p. 536: the cutoff
    multiplies the local L² bounds by its scalar
    or derivative bound, as in 2.4.12, pp. 86–87. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerProductUP InnerMetric InnerNorm
  HilbertFormCompactness PartialFunctionUP PartialNormPower
  PartialAbsolutePartsGraph PartialExtendedOrderLoci MeasureUpperIntegralScale
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasurableNormPower
  MeasureIntegralUP MeasureIntegralScaleLaw MeasureIntegralComparison
  MeasureAbsoluteSummability MeasureAbsoluteEquality MeasureIntegralUniqueness MeasureLpNorm
  ExtendedPositivePower RealPower RealPowerNaturalHausdorff
  EllipticL2 EllipticL2SquaredIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_l2_domination_finite]: pointwise
    norm domination gives the corresponding finite L²
    bound in the last line of Federer 5.2.3, p. 536.
    Both measurable fields retain their partial domains. *)
Theorem elliptic_l2_domination_finite (R : realType) (X : choiceType)
    (V W : lmodType R) (B : V -> V -> R) (C : W -> W -> R)
    (hB : is_inner_product B) (hC : is_inner_product C)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (f : partial_function X (inner_metric_space hB))
    (g : partial_function X (inner_metric_space hC)) (L b : R) :
  0 < L -> is_measure_measurable_function mu f -> is_measure_measurable_function mu g ->
  elliptic_l2_norm mu g = b%:E ->
  measure_almost_everywhere mu [set x | exists v w,
    partial_function_graph f x v /\ partial_function_graph g x w /\
    inner_norm hB v <= L * inner_norm hC w] ->
  exists a : R, elliptic_l2_norm mu f = a%:E /\ 0 <= a /\ a <= L*b.
Proof.
move=> hL hf hg hb hDom.
pose N := inner_norm hB.
pose M := inner_norm hC.
pose hN := inner_norm_real_norm hB.
pose F := partial_norm_power N 2%R f.
pose G := partial_norm_power M 2%R g.
pose Wg := partial_extended_function_scale (L^+2) G.
have hb0 : 0 <= b.
  have h := elliptic_l2_norm_nonnegative hm hg.
  by rewrite hb lee_fin in h.
have hGS := elliptic_l2_squared_integral hm hg.
rewrite hb /extended_positive_power (real_power_natural_exponent 2%N hb0) in hGS.
have hG := @measure_integral_positive_scale R X mu hm (L^+2) G (b^+2)%:E
  (exprn_gt0 2%N hL) hGS.
rewrite -EFinM in hG.
have hWg : is_measure_summable mu Wg by exists (L^+2*b^+2).
have hTwo : (0 < 2 :> R) by rewrite ltr0n.
have hF := @measurable_norm_positive_power R X V N hN mu hm 2%R f hTwo
  (elliptic_inner_norm_measurable hm hf).
have hAE : measure_almost_everywhere mu
    (partial_extended_le_locus (partial_extended_function_absolute_value F) Wg).
  apply: (measure_almost_everywhere_mono hm _ hDom)=> x [v [w [hv [hw hVW]]]].
  have hNv := inner_norm_nonnegative hB v.
  have hMw := inner_norm_nonnegative hC w.
  have hLM := mulr_ge0 (ltW hL) hMw.
  exists (N v ^+ 2)%:E, (L^+2 * M w ^+ 2)%:E; split.
  - exists (N v ^+ 2)%:E; split.
    + exists v; split=> //.
      by rewrite (real_power_natural_exponent 2%N hNv).
    + by rewrite abse_EFin ger0_norm // sqr_ge0.
  - split.
    + exists (M w ^+ 2)%:E; split.
      * exists w; split=> //.
        by rewrite (real_power_natural_exponent 2%N hMw).
      * by rewrite -EFinM.
    + rewrite lee_fin -exprMn (ler_sqr hNv hLM); exact: hVW.
have [[s hs] _] := @measure_dominated_summable R X mu hm _ _ hF hWg hAE.
have hNorm := @elliptic_l2_norm_of_integral R X mu V B hB f s%:E hm hf hs.
pose a := real_power s (2:R)^-1.
change (elliptic_l2_norm mu f = a%:E) in hNorm.
exists a; split; first exact: hNorm.
have ha : 0 <= a.
  have h := elliptic_l2_norm_nonnegative hm hf.
  by rewrite hNorm lee_fin in h.
split=> //.
have hFa := elliptic_l2_squared_integral hm hf.
rewrite hNorm /extended_positive_power (real_power_natural_exponent 2%N ha) in hFa.
have hAbs : is_measure_integral mu (partial_extended_function_absolute_value F) (a^+2)%:E.
  apply: (@nonnegative_absolute_integral_agrees R X mu hm F (a^+2)%:E hFa).
  exact: (@partial_norm_power_almost_nonnegative R X V mu hm N 2%R f (measurable_function_domain hf)).
have hLe := @measure_integral_monotone R X mu hm _ _ _ _ hAbs hG hAE.
have hProd := mulr_ge0 (ltW hL) hb0.
by rewrite -(ler_sqr ha hProd) exprMn; move: hLe; rewrite lee_fin.
Qed.
