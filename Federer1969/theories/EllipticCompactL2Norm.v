(** Federer (1969), 5.2.3, pp. 536–537: continuous fields
    have finite local L² norms on subsets with compact closure
    in the original open domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormClassOneUP NormCompactFunctionBound
  InnerMetric InnerNorm HilbertFormCompactness InnerProductUP GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureUP MeasureBasic MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  MeasureLpNorm MeasurableNormPower MeasureIntegralUP MeasureAbsoluteSummability
  FiniteMeasureBoundedNorm ExtendedRealOrderTopology PartialNormPower PartialFunctionUP PartialFunctionBasic
  PartialAbsolutePartsGraph PartialExtendedOrderLoci ExtendedPositivePower RealPower RealPowerNaturalHausdorff EllipticL2
  EllipticLocalMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_continuous_field_compact_l2_finite]:
    local finiteness in the estimates of Federer 5.2.3,
    pp. 536–537, and 5.2.5, pp. 538–539. The local compact
    bound supplies an actual integrable majorant, by 2.4.4(8). *)
Theorem elliptic_continuous_field_compact_l2_finite (R : realType) m
    (Y : lmodType R) (C : Y -> Y -> R) (hC : is_inner_product C)
    (U K B : set (R_n R m)) (f : R_n R m -> Y) :
  @compact (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R m))) K ->
  K `<=` U -> B `<=` K ->
  norm_class_zero (inner_norm (@euclidean_inner_productP R m)) (inner_norm hC) U f ->
  exists a : R, elliptic_l2_norm (measure_restrict (@euclidean_lebesgue_measure R m) B)
    (partial_function_total (fun x => (f x : inner_metric_space hC))) = a%:E.
Proof.
move=> hK hKU hBK hCont.
pose X := R_n R m.
pose hX := @euclidean_inner_productP R m.
pose T := inner_metric_space hX.
pose GX := inner_norm_real_norm hX.
pose GY := inner_norm_real_norm hC.
pose N := inner_norm hC.
pose mu := @euclidean_lebesgue_measure R m.
pose nu := measure_restrict mu B.
pose hm := euclidean_lebesgue_is_measure R m.
pose hn := measure_restrict_is_measure hm B.
pose F := partial_function_total (fun x : T => (f x : inner_metric_space hC)).
pose G := partial_function_total (fun x : T => (f x : real_norm_metric_space GY)).
have hMeas := @elliptic_restricted_continuous_field_measurable R m Y C hC
  U B f (subset_trans hBK hKU) hCont.
have hMeasG := elliptic_inner_norm_measurable hn hMeas.
have [M [hM hBound]] := @norm_class_zero_compact_bounded R X Y
  (inner_norm hX) N GX GY U K f hK hKU hCont.
have hKFinite := @euclidean_distribution_measure_compact_finite R m K hK.
have hBFinite : (nu setT < +oo)%E.
  rewrite /nu /measure_restrict setIT.
  exact: le_lt_trans (measure_mono hm hBK) hKFinite.
have hB0 := measure_nonnegative hn setT.
have hBFin : nu setT \is a fin_num by rewrite (ge0_fin_numE hB0).
pose mass := fine (nu setT).
have hMass : nu setT = mass%:E := esym (fineK hBFin).
pose maj := partial_function_total
  (fun _ : T => ((M ^+ 2)%:E : extended_real_line R)).
have hMaj := @finite_measure_constant_integral R T nu hn mass (M ^+ 2) hMass.
have hTwo : (0 < 2 :> R) by rewrite ltr0n.
have hLeTwo : (1 <= 2 :> R) by rewrite ler1n.
have hSq := @measurable_norm_positive_power R T Y N GY nu hn 2%R G hTwo hMeasG.
have hBae : measure_almost_everywhere nu B :=
  @measure_restrict_outside_null R T mu hm B (~` B) (fun x hx => hx).
have hDom : measure_almost_everywhere nu
    (partial_extended_le_locus
      (partial_extended_function_absolute_value (partial_norm_power N 2%R G)) maj).
  apply: (@measure_almost_everywhere_mono R T nu hn B _ _ hBae)=> x hx.
  have hN0 := inner_norm_nonnegative hC (f x).
  exists ((N (f x)) ^+ 2)%:E, (M ^+ 2)%:E; split.
  - exists ((N (f x)) ^+ 2)%:E; split.
    + exists (f x); split; first by [].
      by rewrite (real_power_natural_exponent 2%N hN0).
    + by rewrite abse_EFin ger0_norm // sqr_ge0.
  - split; first by [].
    rewrite lee_fin (ler_sqr hN0 (ltW hM)).
    exact: hBound x (@hBK x hx).
have hMajorant : is_measure_summable nu maj by exists (M ^+ 2 * mass).
have [[a ha] _] := @measure_dominated_summable R T nu hn _ _ hSq hMajorant hDom.
have hNorm := @measure_lp_norm_of_integral R T Y N GY nu 2%R G a%:E
  hn hLeTwo hMeasG ha.
by exists (real_power a (2 : R)^-1); exact: hNorm.
Qed.
