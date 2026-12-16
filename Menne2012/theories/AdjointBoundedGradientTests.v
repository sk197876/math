(** Menne (2012), Lemma 7.8, p. 42.
    The actual contracted and mollified tests satisfy the pointwise
    bound given by the essential bound of the original gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates HomSpaceNormTopology RealNormUP NormMetric CompleteMetricUP
  NormRegularity NormDifferentialLocal NormOpenDomainLaws
  CurrentMapDifferential EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  SummableRealArithmetic FiniteInnerNormCompleteness InnerSpaceCountableBase
  InnerOwnNormTopology HomeomorphismUP HomeomorphicCountableBase CountableBaseDenseSet
  VectorDaniellHypotheses EuclideanOwnNormCompleteness EuclideanOwnNormSeparable
  MeasurableFunctionUP PartialFunctionBasic MeasurableTotalBasic
  BorelFunctionBasic NormMetricScaleContinuity
  SmoothingConvolutionUP CompactSmoothConvolutionExistence CompactSmoothConvolutionSmoothness
  EllipticSystemForms.
From Menne2012 Require Import AdjointContraction AdjointSmoothingBounds.
From Menne2012 Require Import AdjointContractionSmoothing
  AdjointContractionGradient AdjointWeakConvolution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundedGradientTests.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation TY := (real_norm_metric_space GY).
Local Notation TH := (real_norm_metric_space GH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Lemma menne_adjoint_hom_space :
  is_complete_metric_space TH /\ is_separable_normed_space GH.
Proof.
have [i [basis hBasis]] := @hom_space_finite_basis R X Y m (@coordinate_basis R m)
  (@coordinate_basisP R m) k (@coordinate_basis R k) (@coordinate_basisP R k).
have hHComplete := @finite_inner_norm_complete R H _ hH i basis hBasis.
have hHSep : is_separable_normed_space GH.
  have [B hB] := @inner_space_countable_open_base R H _ hH i basis hBasis.
  have hHomeo := inner_own_norm_homeomorphism hH.
  have hBase := homeomorphic_countable_base (homeomorphism_left_inverse hHomeo)
    (homeomorphism_right_inverse hHomeo) (homeomorphism_continuous hHomeo)
    (homeomorphism_inverse_continuous hHomeo) hB.
  exact: (@countable_open_base_dense_set [the topologicalType of TH] (0 : TH) _ hBase).
by split.
Qed.

Theorem menne_adjoint_smoothed_contraction_data (a : X)
    (s r eps M b d : R) (u : X -> Y) (Du : X -> H) (w : X -> R) :
  0 < s -> s*r + eps < r ->
  (forall x, r < NX (x-a) -> u x = 0) ->
  is_measure_measurable_function Leb (partial_function_total (u : X -> TY)) ->
  is_measure_measurable_function Leb (partial_function_total (Du : X -> TH)) ->
  Int (fun x => NY (u x)) b -> Int (fun x => NH (Du x)) d ->
  menne_adjoint_has_weak_gradient u Du ->
  measure_almost_everywhere Leb [set x | NH (Du x) <= M] ->
  norm_class_all_orders GX GS setT w ->
  (forall x, eps < NX x -> w x = 0) ->
  (forall x, 0 <= w x) -> Int w 1 ->
  let U := [set x | NX (x-a) < r] in
  exists (theta : X -> Y) (G : X -> H),
    is_smoothing_convolution GY w (@menne_adjoint_contracted_field R m k a s u) theta /\
    is_smoothing_convolution GH w (@menne_adjoint_contracted_gradient R m k a s Du) G /\
    @current_map_differential R m k setT theta = G /\
    norm_class_all_orders GX GY setT theta /\
    is_elliptic_system_test U theta /\
    forall x, U x -> NH (@current_map_differential R m k U theta x) <= s^-1 * M.
Proof.
move=> hs hr hOff hu hDu hb hd hWeak hBound hw hWoff hNonneg hMass U.
pose uC := @menne_adjoint_contracted_field R m k a s u.
pose dC := @menne_adjoint_contracted_gradient R m k a s Du.
have hField := @menne_adjoint_contraction_locally_integrable R m Y NY GY a s u b hs hu hb.
pose dS x := s^-1 *: Du x.
have hDsMeas : is_measure_measurable_function Leb (partial_function_total (dS : X -> TH)).
  exact: (@measurable_total_borel_postcomposition R X TH TH Leb hLeb Du
    (fun z : TH => (s^-1 *: z : TH)) hDu
    (continuous_borel_function (@real_norm_metric_scale_continuous R H NH GH s^-1))).
have hDsInt : Int (fun x => NH (dS x)) (s^-1*d).
  have h := @real_total_integral_scale R X Leb hLeb _ _ s^-1 hd.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph /dS inner_normZ ger0_norm // invr_ge0 ltW.
have hDField := @menne_adjoint_contraction_locally_integrable R m H NH GH a s dS
  (s^-1*d) hs hDsMeas hDsInt.
have hComplete := @euclidean_own_norm_complete R k.
have hSep := @euclidean_own_norm_separable R k.
have [hHComplete hHSep] := menne_adjoint_hom_space.
have [theta hConv] := @compact_smooth_convolution_exists R m Y NY GY
  hComplete hSep uC hField w hw eps hWoff.
have [G hConvD] := @compact_smooth_convolution_exists R m H NH GH
  hHComplete hHSep dC hDField w hw eps hWoff.
have hSmooth := @compact_smooth_convolution_smooth R m Y NY GY
  hComplete hSep uC hField w eps theta hw hWoff hConv.
have hWeakC := @menne_7_8_contracted_weak_gradient R m k a s u Du hs hWeak.
have eG := @menne_7_8_weak_convolution_gradient R m k uC theta dC G w eps
  hField hWeakC hw hWoff hConv hConvD.
have eDU x : U x -> @current_map_differential R m k U theta x = G x.
  move=> hx; rewrite -eG.
  apply: current_map_differential_unique.
  apply: (@norm_differential_restrict R X Y NX NY setT U theta x _ (fun _ _ => I)).
  - exact: (@norm_open_ball_domain_interior R X NX GX a r x hx).
  exact: (@current_map_differential_actual R m k setT theta hSmooth x I).
have hOffC z : ~ (NX (z-a) <= s*r) -> uC z = 0.
  move=> hz.
  apply: (@menne_7_8_contracted_field_support R m k a s r u hs hOff).
  by rewrite ltNge; apply/negP.
have hBoundC := @menne_7_8_contracted_gradient_almost_bound R m k a s Du M hs hBound.
exists theta,G; split=> //; split=> //; split=> //; split=> //.
exact: (@menne_7_8_contracted_smoothing_tests R m k a (s*r) r eps (s^-1*M)
  w uC theta dC G hr hWoff hOffC hConv hSmooth hNonneg hMass hConvD eDU hBoundC).
Qed.
Theorem menne_7_8_smoothed_contraction_gradient_bound (a : X)
    (s r eps M b d : R) (u : X -> Y) (Du : X -> H) (w : X -> R) :
  0 < s -> s*r + eps < r ->
  (forall x, r < NX (x-a) -> u x = 0) ->
  is_measure_measurable_function Leb (partial_function_total (u : X -> TY)) ->
  is_measure_measurable_function Leb (partial_function_total (Du : X -> TH)) ->
  Int (fun x => NY (u x)) b -> Int (fun x => NH (Du x)) d ->
  menne_adjoint_has_weak_gradient u Du ->
  measure_almost_everywhere Leb [set x | NH (Du x) <= M] ->
  norm_class_all_orders GX GS setT w ->
  (forall x, eps < NX x -> w x = 0) ->
  (forall x, 0 <= w x) -> Int w 1 ->
  let U := [set x | NX (x-a) < r] in
  exists theta : X -> Y,
    is_smoothing_convolution GY w (@menne_adjoint_contracted_field R m k a s u) theta /\
    is_elliptic_system_test U theta /\
    forall x, U x -> NH (@current_map_differential R m k U theta x) <= s^-1 * M.
Proof.
move=> hs hr hOff hu hDu hb hd hWeak hBound hw hWoff hNonneg hMass U.
have [theta [G [hC [_ [_ [_ [hT hB]]]]]]] := @menne_adjoint_smoothed_contraction_data
  a s r eps M b d u Du w hs hr hOff hu hDu hb hd hWeak hBound hw hWoff hNonneg hMass.
by exists theta.
Qed.
End BoundedGradientTests.
