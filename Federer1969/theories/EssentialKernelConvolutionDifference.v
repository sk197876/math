(** Federer (1969), 5.2.7, p. 542: a translated difference of
    convolution values is bounded by the kernel's local L1 difference. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations RealNormUP NormMetric
  NormBoundedBilinearUP TensorUP PartialFunctionBasic MeasureUP
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureVectorIntegralUP TotalVectorIntegralArithmetic TotalVectorIntegralEstimate
  VectorDaniellHypotheses InvariantVectorIntegral MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic EssentialKernelConvolutionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelConvolutionDifference.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Variables (f : X -> U) (K : X -> V) (g : X -> W).

(** Source for [bilinear_kernel_convolution_difference_integral]:
    Federer 5.2.7, p. 542, translated formula inside the first norm
    after the polar estimate. Apply the proved Lebesgue substitution
    in one term before subtracting the vector integrals. *)
Lemma bilinear_kernel_convolution_difference_integral (x h:X) :
  bilinear B -> is_separable_normed_space hNW ->
  is_bilinear_kernel_convolution hNW B f K g ->
  is_measure_vector_integral mu (partial_function_total
    (fun w => (B (f (x-w)) (K (w+h)-K w) : real_norm_metric_space hNW)))
    (g (x+h)-g x).
Proof.
move=>hLinear hSep hG.
have hInj : injective (fun w:X=>w+h) := addIr h.
have hPlus := @invariant_total_vector_integral R X W NW hNW mu hm (fun w=>w+h)
  (fun w=>B (f (x+h-w)) (K w)) (g (x+h)) hSep hInj
  (@euclidean_distribution_measure_translation R m h) (hG (x+h)).
have hSame : (fun w:X=>B (f (x+h-(w+h))) (K (w+h))) =
    (fun w:X=>B (f (x-w)) (K (w+h))).
  by apply: funext=>w; rewrite [w+h]addrC addrKA.
rewrite hSame in hPlus.
have hDiff := @total_vector_integral_subtract R X W NW hNW mu hm
  (fun w=>B (f (x-w)) (K (w+h))) (fun w=>B (f (x-w)) (K w))
  (g (x+h)) (g x) hPlus (hG x).
have hBdiff : (fun w:X=>B (f (x-w)) (K (w+h))-B (f (x-w)) (K w)) =
    (fun w:X=>B (f (x-w)) (K (w+h)-K w)).
  apply: funext=> w.
  have hc := hLinear.2 (f (x-w)) (-1) (K w) (K (w+h)).
  rewrite !scaleN1r [(-K w)+_]addrC [(-B _ _)+_]addrC in hc.
  exact: esym hc.
by rewrite hBdiff in hDiff.
Qed.

(** Source for [bilinear_kernel_convolution_difference_bound]:
    Federer 5.2.7, p. 542, the second line of the difference estimate.
    A bound for the input norm multiplies the integral of the translated
    kernel difference on a set containing the reflected support. *)
Theorem bilinear_kernel_convolution_difference_bound (x h : X) (C M a : R) (S : set X) :
  bilinear B -> 0<=C -> (forall u v, NW (B u v)<=C*(NU u*NV v)) ->
  (forall u, NU (f u)<=M) -> (forall w, ~S w -> f (x-w)=0) ->
  is_separable_normed_space hNW -> is_bilinear_kernel_convolution hNW B f K g ->
  is_measure_integral mu (real_total_integrand (fun w=>
    if pselect (S w) then NV (K (w+h)-K w) else 0)) a%:E ->
  NW (g (x+h)-g x)<=(C*M)*a.
Proof.
move=>hLinear hC hBound hM hOff hSep hG hNorm.
have hDiff := bilinear_kernel_convolution_difference_integral x h hLinear hSep hG.
have hMajorant := @real_total_integral_scale R X mu hm _ a (C*M) hNorm.
apply: (@total_vector_integral_dominated_norm R X W NW hNW mu hm
  (fun w=>B (f (x-w)) (K (w+h)-K w)) (g (x+h)-g x)
  (fun w=>(C*M)*(if pselect (S w) then NV (K (w+h)-K w) else 0))
  ((C*M)*a) hDiff hMajorant)=>w.
apply: le_trans (hBound (f (x-w)) (K (w+h)-K w)) _.
case: (pselect (S w))=>hw.
- have hProduct : NU (f (x-w))*NV (K (w+h)-K w) <= M*NV (K (w+h)-K w) :=
    ler_wpM2r (real_seminorm_nonnegative hNV.1 (K (w+h)-K w)) (hM (x-w)).
  have hScaled := ler_wpM2l hC hProduct.
  by rewrite [C*(M*NV (K (w+h)-K w))]mulrA in hScaled.
- by rewrite (hOff _ hw) (real_seminorm_zero hNU.1) !mul0r !mulr0.
Qed.
End KernelConvolutionDifference.
