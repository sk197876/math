(** Federer (1969), 5.2.7, p. 542: existence and the alternate
    formula for the convolution with a locally summable kernel. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness FiniteCoordinates FiniteNormEquivalence
  RealNormUP NormMetric CompleteMetricUP NormBoundedBilinearUP
  PartialFunctionBasic MeasureUP MeasurableFunctionUP MeasurableGraphEquivalence
  PushforwardMeasurabilityTransfer EuclideanReflectionTranslation
  EuclideanLebesgueDimensions SmoothCompactSet LocallyIntegrableVectorFieldUP
  MeasureVectorIntegralUP TotalVectorIntegralDomination
  VectorDaniellHypotheses MeasurableBoundedBilinearProduct InvariantVectorIntegral
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  EssentialKernelConvolutionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelConvolutionExistence.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Hypothesis hB : norm_bounded_bilinear NU NV NW B.
Variables (f : X -> U) (K : X -> V).

(** Source for [bilinear_kernel_convolution_at_exists]: Federer 5.2.7,
    p. 542, existence of the original paired integral. A ball about
    the point of evaluation contains the support of the reflected input.
    The norm of that input multiplies the kernel's local norm integral. *)
Lemma bilinear_kernel_convolution_at_exists x r M :
  0 <= M ->
  (forall z, NU (f z) <= M) ->
  (forall z, r < N z -> f z = 0) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space (real_norm_metric_space hNW) ->
  is_measure_measurable_function mu (partial_function_total (fun z => (f z : real_norm_metric_space hNU))) ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  exists y, is_measure_vector_integral mu
    (partial_function_total (fun w => (B (f (x-w)) (K w) : real_norm_metric_space hNW))) y.
Proof.
move=> hM hBound hOff hSepU hSepV hSepW hComplete hMeas hLocal.
have hCan := @euclidean_reflection_translation_involutive R m x.
have hPull := @measurable_function_pushforward_precompose R X X
  (real_norm_metric_space hNU) (fun w => x-w) mu
  (partial_function_total (fun z => (f z : real_norm_metric_space hNU))) (can_inj hCan).
rewrite (@euclidean_reflection_translation_measure R m x) in hPull.
have hInput : is_measure_measurable_function mu
    (partial_function_total (fun w => (f (x-w) : real_norm_metric_space hNU))).
  apply: (measurable_function_graph_equivalent _ (hPull hMeas)) => w y.
  reflexivity.
have hPaired := @measurable_bounded_bilinear_product R X U V W NU NV NW
  hNU hNV hNW mu hm B hB (fun w=>f (x-w)) K hSepU hSepV hInput
  (locally_integrable_vector_measurable hLocal).
pose ball := @Build_smooth_compact_set R X N hN (fun _=>True) [set w|N (w-x)<=r]
  (fun _ _=>Logic.I)
  (@finite_norm_closed_ball_compact R X m (@coordinate_basis R m) (@coordinate_basisP R m) N hN x r).
have [a ha] := locally_integrable_vector_compact_norm hLocal ball.
have [hLinear [C [hC hc]]] := hB.
have hDominates w : NW (B (f (x-w)) (K w)) <=
    (C*M)*(if pselect (smooth_compact_carrier ball w) then NV (K w) else 0).
  case: (pselect (smooth_compact_carrier ball w))=> hw.
  - have hProduct : NU (f (x-w))*NV (K w) <= M*NV (K w) :=
      ler_wpM2r (real_seminorm_nonnegative hNV.1 (K w)) (hBound (x-w)).
    have hEstimate : NW (B (f (x-w)) (K w)) <= C*(M*NV (K w)) :=
      le_trans (hc (f (x-w)) (K w)) (ler_wpM2l hC hProduct).
    by rewrite mulrA in hEstimate.
  - rewrite mulr0; apply: le_trans (hc _ _) _.
    have hxw : r < N (x-w).
      rewrite (real_seminorm_subtract hN.1 x w) ltNge; exact/negP.
    by rewrite (hOff _ hxw) (real_seminorm_zero hNU.1) mul0r mulr0.
have hScalar := @real_total_integral_scale R X mu hm _ a (C*M) ha.
have [y [hy _]] := @dominated_total_vector_integral_exists R X W NW hNW
  hComplete mu hm (fun w=>B (f (x-w)) (K w)) _ _ hSepW hPaired hScalar hDominates.
by exists y.
Qed.

(** Source for [bilinear_kernel_convolution_exists]: Federer 5.2.7,
    p. 542. The pointwise integral defines a field on the entire source
    space. The bounded compactly supported input and the locally summable
    kernel enter independently. *)
Theorem bilinear_kernel_convolution_exists r M :
  0 <= M ->
  (forall z, NU (f z) <= M) ->
  (forall z, r < N z -> f z = 0) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space (real_norm_metric_space hNW) ->
  is_measure_measurable_function mu (partial_function_total (fun z => (f z : real_norm_metric_space hNU))) ->
  @is_locally_integrable_vector_field R X V N NV hN hNV mu K ->
  exists g, is_bilinear_kernel_convolution hNW B f K g.
Proof.
move=> hM hBound hOff hSepU hSepV hSepW hComplete hMeas hLocal.
have hAt (x:X) : exists y:W, is_measure_vector_integral mu
  (partial_function_total (fun w => (B (f (x-w)) (K w) : real_norm_metric_space hNW))) y.
  exact: (@bilinear_kernel_convolution_at_exists x r M hM hBound hOff
    hSepU hSepV hSepW hComplete hMeas hLocal).
have [g hG] := choice hAt.
exists g=>x; exact: hG x.
Qed.

(** Source for [bilinear_kernel_convolution_alternate_integral]: Federer
    5.2.7, p. 542, the second convolution display. Substitute w := x-u
    with the measure-preserving involution proved for 4.1.2. *)
Theorem bilinear_kernel_convolution_alternate_integral g :
  is_separable_normed_space hNW -> is_bilinear_kernel_convolution hNW B f K g ->
  forall x, is_measure_vector_integral mu
    (partial_function_total (fun u => (B (f u) (K (x-u)) : real_norm_metric_space hNW))) (g x).
Proof.
move=> hSep hConv x.
have hInv := @euclidean_reflection_translation_involutive R m x.
have hI := @invariant_total_vector_integral R X W NW hNW mu hm (fun z=>x-z)
  (fun w=>B (f (x-w)) (K w)) (g x) hSep
  (can_inj hInv) (@euclidean_reflection_translation_measure R m x) (hConv x).
have hEq : (fun u : X => B (f (x-(x-u))) (K (x-u))) =
    (fun u : X => B (f u) (K (x-u))).
  by apply: funext => u; rewrite hInv.
by rewrite hEq in hI.
Qed.
End KernelConvolutionExistence.
