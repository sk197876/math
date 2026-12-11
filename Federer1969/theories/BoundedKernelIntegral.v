(** Federer (1969), 5.2.8(2), pp. 542–543. The kernel
    is restricted to the given ball or shell. Its integrable
    norm controls convolution against a bounded Hölder field. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations TensorUP EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric CompleteMetricUP VectorDaniellHypotheses
  NormBoundedBilinearUP RealPower EuclideanLebesgueDimensions
  EuclideanReflectionTranslation PartialFunctionBasic MeasureUP
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableTotalCutoff
  PushforwardMeasurabilityTransfer MeasurableBoundedBilinearProduct
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  MeasureVectorIntegralUP TotalVectorIntegralDomination TotalVectorIntegralArithmetic
  TotalVectorIntegralEstimate EssentialKernelConvolutionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section BoundedKernelIntegral.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV)
  (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : bilinear B.
Hypothesis hPair : forall u v, NW (B u v) <= NU u * NV v.
Variables (f : X -> U) (K : X -> V).
Variable A : set X.
Local Notation L := (fun w => if pselect (A w) then K w else 0).
Variables (F : X -> R) (a M : R).
Hypothesis hF : forall w, NV (L w) <= F w.
Hypothesis hScalar : is_measure_integral mu (real_total_integrand F) a%:E.
Hypothesis hM : 0 <= M.
Hypothesis hInput : forall x, NU (f x) <= M.

(** Source for [bounded_kernel_convolution_exists]: Federer 5.2.8,
    pp. 542–543, the truncated convolution and its supremum bound.
    The finite integral of the kernel norm is the scalar majorant
    used in the vector integral from 4.1.2. *)
Theorem bounded_kernel_convolution_exists :
  measure_measurable mu A ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (f x : real_norm_metric_space hNU))) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (K x : real_norm_metric_space hNV))) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW ->
  is_complete_metric_space (real_norm_metric_space hNW) ->
  exists g, is_bilinear_kernel_convolution hNW B f L g /\
    forall x, NW (g x) <= M * a.
Proof.
move=> hA hMeasInput hMeasKernel hSU hSV hSW hComplete.
have hLocal := @measurable_total_cutoff R X (real_norm_metric_space hNV)
  mu hm A (fun w => (K w : real_norm_metric_space hNV)) 0 hA hMeasKernel.
have hBounded : norm_bounded_bilinear NU NV NW B.
  split; first exact hB.
  exists 1; split; first exact ler01.
  by move=>u v; rewrite mul1r.
have hScale := @real_total_integral_scale R X mu hm F a M hScalar.
have hAt x : exists y : W,
    is_measure_vector_integral mu
      (partial_function_total (fun w =>
        (B (f (x - w)) (L w) : real_norm_metric_space hNW))) y /\
    NW y <= M * a.
  have hInv := @euclidean_reflection_translation_involutive R m x.
  have hPull := @measurable_function_pushforward_precompose R X X
    (real_norm_metric_space hNU) (fun w => x-w) mu
    (partial_function_total (fun z => (f z : real_norm_metric_space hNU)))
    (can_inj hInv).
  rewrite (@euclidean_reflection_translation_measure R m x) in hPull.
  have hTranslate : is_measure_measurable_function mu
      (partial_function_total (fun w =>
        (f (x-w) : real_norm_metric_space hNU))).
    apply: (measurable_function_graph_equivalent _ (hPull hMeasInput)).
    by move=>w z.
  have hPairMeas := @measurable_bounded_bilinear_product R X U V W
    NU NV NW hNU hNV hNW mu hm B hBounded
    (fun w=>f (x-w)) L hSU hSV hTranslate hLocal.
  apply: (@dominated_total_vector_integral_exists R X W NW hNW hComplete
    mu hm (fun w=>B (f (x-w)) (L w)) _ _ hSW hPairMeas hScale)=>w.
  change (NW (B (f (x-w)) (L w)) <= M * F w).
  have hFirst := ler_wpM2r (real_seminorm_nonnegative hNV.1 (L w))
    (hInput (x-w)).
  have hSecond := ler_wpM2l hM (hF w).
  exact: le_trans (hPair _ _) (le_trans hFirst hSecond).
have [g hg] := choice hAt.
exists g; split=>x; [exact: (hg x).1 | exact: (hg x).2].
Qed.

(** Source for [bounded_kernel_convolution_holder]: Federer 5.2.8(2),
    p. 543. Apply the input Hölder bound to both translated points
    and integrate against the norm of the same restricted kernel. *)
Theorem bounded_kernel_convolution_holder (g : X -> W) (delta beta : R) :
  0 <= beta ->
  (forall x y, NU (f x - f y) <= beta * real_power (N (x-y)) delta) ->
  is_bilinear_kernel_convolution hNW B f L g ->
  forall x y, NW (g x - g y) <=
    beta * real_power (N (x-y)) delta * a.
Proof.
move=> hBeta hHolder hG x y.
have hI := @total_vector_integral_subtract R X W NW hNW mu hm
  (fun w => B (f (x-w)) (L w)) (fun w => B (f (y-w)) (L w))
  (g x) (g y) (hG x) (hG y).
pose c := beta * real_power (N (x-y)) delta.
have hC : 0 <= c := mulr_ge0 hBeta (real_power_nonnegative _ _).
have hIscale := @real_total_integral_scale R X mu hm F a c hScalar.
apply: (@total_vector_integral_dominated_norm R X W NW hNW mu hm
  _ _ _ _ hI hIscale)=>w.
have hSub : B (f (x-w) - f (y-w)) (L w) =
    B (f (x-w)) (L w) - B (f (y-w)) (L w).
  have h := hB.1 (L w) (-1) (f (y-w)) (f (x-w)).
  by rewrite !scaleN1r [(-f (y-w))+_]addrC [(-B _ _)+_]addrC in h.
change (NW (B (f (x-w)) (L w) - B (f (y-w)) (L w)) <= c * F w).
rewrite -hSub.
have hShift : (x-w)-(y-w) = x-y by rewrite opprB addrA subrK.
have hInputBound : NU (f (x-w) - f (y-w)) <= c.
  by rewrite /c -hShift; exact: hHolder.
have hFirst := ler_wpM2r (real_seminorm_nonnegative hNV.1 (L w)) hInputBound.
have hSecond := ler_wpM2l hC (hF w).
exact: le_trans (hPair _ _) (le_trans hFirst hSecond).
Qed.
End BoundedKernelIntegral.
