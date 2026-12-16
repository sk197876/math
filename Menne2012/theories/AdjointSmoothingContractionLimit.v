(** Menne (2012), Lemma 7.8, p. 42.
    The contraction and smoothing errors can be made small simultaneously. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormMetricScaleContinuity
  NormRegularity NormClassZeroTotalMeasurable CompleteMetricUP
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP MeasurableNormedFunctionUP PartialFunctionBasic
  MeasurableTotalBasic BorelFunctionBasic SummableRealFunctionUP SummableRealArithmetic
  TopologicalBorel VectorDaniellHypotheses VectorLoneApproximation
  SeparableTargetNormedMeasurability MeasurableTotalNormedArithmetic
  SmoothingConvolutionUP SmoothingConvolutionArithmetic SmoothingKernelUP SmoothingDilationUP
  SmoothingDilationSmooth SmoothingDilationNonzeroRadius SmoothingDilationIntegral
  CompactSmoothConvolutionExistence CompactSmoothConvolutionSmoothness.
From Menne2012 Require Import AdjointContraction AdjointContractionSmoothing
  AdjointContractionLimit.
From Menne2012 Require Import AdjointSmoothingLoneBound AdjointSmoothingLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContractionSmoothingLimit.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NX := (inner_norm hX).
Local Notation T := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Variables (V : lmodType R) (NV : V -> R).
Hypothesis GV : is_real_norm NV.
Local Notation TV := (real_norm_metric_space GV).
Local Notation Meas f := (is_measure_measurable_function Leb (partial_function_total (f : X -> TV))).

Theorem menne_adjoint_smoothed_contraction_lone_limit (a : X)
    (phi : X -> R) (family : R -> X -> R) (f : X -> V) (b : R) :
  is_complete_metric_space TV -> is_separable_normed_space GV ->
  Meas f -> Int (fun x => NV (f x)) b ->
  is_smoothing_kernel phi -> is_smoothing_dilation phi family ->
  is_vector_lone_approximable NV Leb
    (@menne_adjoint_compact_lipschitz_field R m V NV GV a) f ->
  forall e : R, 0 < e -> exists delta tau : R, 0 < delta /\ 0 < tau /\
    forall (s c eps : R) (g : X -> V),
      0 < s -> 1-delta < s <= 1 -> `|c-1| < delta -> 0 < eps < tau ->
      is_smoothing_convolution GV (family eps)
        (fun x => c*:f (@menne_adjoint_contraction_source R m a s x)) g ->
      exists d : R, Int (fun x => NV (g x-f x)) d /\ d < e.
Proof.
move=> hComplete hSep hf hb hPhi hFamily hApprox e he.
have [D [hCount hDense]] := hSep.
have hMeasNorm (v : X -> TV) : Meas v ->
    is_measurable_normed_function Leb (partial_function_total v).
  exact: (@separable_target_measurable_normed R X V NV GV D Leb hLeb
    (partial_function_total v) hCount hDense).
have hF := @menne_adjoint_lone_locally_integrable R m V NV GV f b hf hb.
have he2 : 0 < e/2 by rewrite divr_gt0 // ltr0n.
have [delta [hd hCon]] := @menne_adjoint_contraction_lone_limit R m V NV GV a f
  hSep hf hApprox (e/2) he2.
have hFamilyExist eps : exists g : X -> V,
    0 < eps -> is_smoothing_convolution GV (family eps) f g.
  case: (pselect (0 < eps))=> heps; last by exists (fun _ => 0).
  have hW := @smoothing_dilation_smooth R m phi hPhi family hFamily eps heps.
  have hOff := @smoothing_dilation_zero_beyond_radius R m phi family hPhi hFamily eps heps.
  have [g hg] := @compact_smooth_convolution_exists R m V NV GV hComplete hSep
    f hF (family eps) hW eps hOff.
  by exists g.
have [G hG] := choice hFamilyExist.
have [tau [ht hSmooth]] := @menne_adjoint_smoothing_lone_limit R m V NV GV
  a phi family f G hComplete hSep hF hPhi hFamily hApprox hG (e/2) he2.
exists delta,tau; split=> //; split=> // s c eps g hs hsNear hc /andP [heps hET] hg.
pose pull := @menne_adjoint_contraction_source R m a s.
pose cF x := c*:f (pull x).
have hPull := @menne_adjoint_contraction_measurable R m a s
  [the topologicalType of TV] f hs hf.
have hCMeas : Meas cF.
  exact: (@measurable_total_borel_postcomposition R X TV TV Leb hLeb _
    (fun z : TV => (c*:z : TV)) hPull
    (continuous_borel_function (@real_norm_metric_scale_continuous R V NV GV c))).
have hCI := @menne_adjoint_contraction_integral R m a s (fun x => NV (f x)) b hs hb.
have hScaled := @real_total_integral_scale R X Leb hLeb _ _ `|c| hCI.
have hCNorm : Int (fun x => NV (cF x)) (`|c|*(s^+m*b)).
  apply: (measure_integral_graph_equivalent _ hScaled)=> x z.
  by rewrite !real_total_integrand_graph /cF (real_seminorm_scale GV.1).
have hCField := @menne_adjoint_lone_locally_integrable R m V NV GV cF _ hCMeas hCNorm.
have hNeg := @measurable_normed_total_scale R X V NV GV Leb hLeb (-1) f (hMeasNorm _ hf).
have hDiffNorm := @measurable_normed_total_add R X V NV GV Leb hLeb
  cF (fun x => (-1)*:f x) (hMeasNorm _ hCMeas) hNeg.
have eDiff : (fun x => cF x+(-1)*:f x) = (fun x => cF x-f x).
  by apply: funext=> x; rewrite scaleN1r.
rewrite eDiff in hDiffNorm.
have [dC [hDC hdC]] := hCon s c hsNear hc.
have hDiffField := @menne_adjoint_lone_locally_integrable R m V NV GV _ dC hDiffNorm.1 hDC.
have hW := @smoothing_dilation_smooth R m phi hPhi family hFamily eps heps.
have hOff := @smoothing_dilation_zero_beyond_radius R m phi family hPhi hFamily eps heps.
have hWnn := @smoothing_dilation_nonnegative R m phi hPhi family hFamily eps heps.
have hMass := @smoothing_dilation_integral_one R m phi family hPhi hFamily eps heps.
have hCConv := @smoothing_convolution_subtract R m V NV GV (family eps)
  cF f g (G eps) hg (hG eps heps).
have [d1 [hD1 hd1]] := @menne_adjoint_smoothing_lone_bound R m V NV GV
  (family eps) (fun x => cF x-f x) (fun x => g x-G eps x) eps dC
  hComplete hSep hDiffField hW hOff hWnn hMass hDC hCConv.
have [d2 [hD2 hd2]] := hSmooth eps (introT andP (conj heps hET)).
have hClass := @compact_smooth_convolution_smooth R m V NV GV hComplete hSep
  cF hCField (family eps) eps g hW hOff hg.
have hopen U : @open T U -> measure_measurable Leb U.
  by move=> h; exact: (@euclidean_distribution_measure_borel R m U (open_borel_set h)).
have hgm := @norm_class_zero_total_measurable R X V NX NV GX GV Leb hLeb hopen g
  (norm_class_continuous (hClass 0%N)).
have [d [hD hdB]] := @vector_norm_error_transfer_integral R X V NV GV Leb hLeb
  g (G eps) f _ _ (hMeasNorm _ hgm) (hMeasNorm _ hf) hD1 hD2.
exists d; split=> //.
lra.
Qed.
End ContractionSmoothingLimit.
