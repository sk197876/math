(** Menne (2012), Lemma 7.8, p. 42.
    Integrate the uniform smoothing error of a compact Lipschitz field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric NormRegularity
  NormClassZeroTotalMeasurable EuclideanLebesgueDimensions EuclideanAdditiveGroup
  EuclideanNormClosedBalls EuclideanClosedBallGrowth EuclideanDistributionMeasureContext
  MetricClosedBalls MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP SummableRealArithmetic MeasureExtendedCharacteristicIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed TopologicalBorel
  PartialFunctionBasic MeasurableFunctionUP MeasurableNormedFunctionUP
  SeparableTargetNormedMeasurability SeparableVectorLone
  VectorDaniellPairingMeasurability LocallyIntegrableVectorFieldUP CompleteMetricUP VectorDaniellHypotheses
  SmoothingConvolutionUP SmoothingKernelUP SmoothingDilationUP
  SmoothingDilationSmooth SmoothingDilationNonzeroRadius SmoothingLipschitzError
  CompactConvolutionSupport CompactSmoothConvolutionSmoothness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothingError.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NX := (inner_norm hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Variables (V : lmodType R) (NV : V -> R).
Hypothesis GV : is_real_norm NV.
Local Notation TV := (real_norm_metric_space GV).

Theorem menne_adjoint_smoothing_lipschitz_lone
    (phi : X -> R) (family : R -> X -> R) (f g : X -> V)
    (a : X) (r eps L : R) :
  is_complete_metric_space TV -> is_separable_normed_space GV ->
  is_locally_integrable_vector_field GX GV Leb f ->
  is_smoothing_kernel phi -> is_smoothing_dilation phi family ->
  0 < r -> 0 < eps -> 0 <= L ->
  (forall z, r < NX (z-a) -> f z = 0) ->
  (forall x y, NV (f x-f y) <= L*NX (x-y)) ->
  is_smoothing_convolution GV (family eps) f g ->
  exists b : R, Int (fun z => NV (g z-f z)) b /\
    b <= (L*eps)*((@euclidean_closed_unit_volume R m)*(r+eps)^+m).
Proof.
move=> hComplete hSep hField hPhi hFamily hr he hL hOff hLip hG.
have hW := @smoothing_dilation_smooth R m phi hPhi family hFamily eps he.
have hWoff := @smoothing_dilation_zero_beyond_radius R m phi family hPhi hFamily eps he.
have hErr := @smoothing_lipschitz_error_bound R m V NV GV hComplete
  phi hPhi family hFamily eps f g L he hL hG hLip.
have hSmooth := @compact_smooth_convolution_smooth R m V NV GV hComplete
  hSep f hField (family eps) eps g hW hWoff hG.
have hOpen U : @open T U -> measure_measurable Leb U.
  by move=> h; exact: (@euclidean_distribution_measure_borel R m U (open_borel_set h)).
have hGMeas := @norm_class_zero_total_measurable R X V NX NV GX GV Leb hLeb hOpen g
  (norm_class_continuous (hSmooth 0%N)).
have hFMeas := @locally_integrable_vector_measurable R X V NX NV GX GV Leb f hField.
have [D [hCount hDense]] := hSep.
have hMeasNorm (v : X -> TV) :
    is_measure_measurable_function Leb (partial_function_total v) ->
    is_measurable_normed_function Leb (partial_function_total v).
  exact: (@separable_target_measurable_normed R X V NV GV D Leb hLeb
    (partial_function_total v) hCount hDense).
have hMeas := (@total_vector_lone_distance_integral R X V NV GV Leb hLeb
  g f (hMeasNorm _ hGMeas) (hMeasNorm _ hFMeas)).1.
pose K := [set x : T | NX (x-a) <= r].
pose C := [set x : T | NX (x-a) <= r+eps].
have hGoff : forall x, ~C x -> g x = 0.
  apply: (@compact_convolution_support_bound R X V NX NV GV Leb hLeb
    K C eps (family eps) f g hWoff _ _ hG).
  - move=> x z hz hNear.
    have e : x-a = (x-z)+(z-a) by rewrite addrA subrK.
    change (NX (x-a) <= r+eps).
    rewrite e [r+eps]addrC.
    exact: le_trans (inner_norm_triangle hX (x-z) (z-a)) (lerD hNear hz).
  move=> z hz; apply: hOff.
  by rewrite ltNge; apply/negP.
have hFoff x : ~C x -> f x=0.
  move=> hx; apply: hOff.
  have hR : r+eps < NX (x-a) by rewrite ltNge; apply/negP.
  have hLe : r <= r+eps by rewrite lerDl ltW.
  exact: le_lt_trans hLe hR.
have eC : C = metric_closed_ball (a : T) (r+eps) by rewrite euclidean_norm_closed_ballE.
have hC : compact C by rewrite eC; exact: euclidean_norm_closed_ball_compact.
have hCMeas := @euclidean_distribution_measure_borel R m C
  (closed_borel_set (compact_closed (@metric_hausdorff R T) hC)).
pose vol := (@euclidean_closed_unit_volume R m)*(r+eps)^+m.
have hMass : Leb C = vol%:E.
  rewrite eC /vol euclidean_norm_closed_ball_measure //.
  exact: addr_gt0 hr he.
pose chi := @CharacteristicFunction.value R X C.
have hChi := @CharacteristicFunction.laws R X C.
have hChiI := @measure_total_characteristic_integral R X Leb hLeb C chi hChi hCMeas.
rewrite hMass in hChiI.
have hChiR : Int chi vol.
  apply: (measure_integral_graph_equivalent _ hChiI)=> x z.
  by rewrite real_total_integrand_graph.
have hDom x : `|NV (g x-f x)| <= (L*eps)*chi x.
  rewrite (ger0_norm (real_seminorm_nonnegative GV.1 _)).
  case: (pselect (C x))=> hx.
  - rewrite /chi (characteristic_on_set hChi hx) mulr1; exact: hErr x.
  by rewrite /chi (characteristic_off_set hChi hx) mulr0
    (hGoff x hx) (hFoff x hx) subr0 (real_seminorm_zero GV.1).
have hMajorant := @real_total_integral_scale R X Leb hLeb chi vol (L*eps) hChiR.
have [b [hb hB]] := @real_total_dominated_integral R X Leb hLeb _ _ _ hMeas hMajorant hDom.
exists b; split=> //.
exact: le_trans (ler_norm _) hB.
Qed.
End SmoothingError.
