(** Federer (1969), 5.2.7, p. 542: assemble the actual
    integrals of all kernel directions into a linear differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormMetric CompleteMetricUP NormBoundedBilinearUP
  VectorDaniellHypotheses PartialFunctionBasic MeasurableFunctionUP EuclideanLebesgueDimensions
  LocallyIntegrableVectorFieldUP EssentialKernelConvolutionUP EssentialKernelConvolutionExistence
  EssentialKernelInputLinearDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section KernelDifferentialFamily.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variables U V W : lmodType R.
Variables (NU : U -> R) (NV : V -> R) (NW : W -> R).
Hypotheses (hNU : is_real_norm NU) (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variable B : U -> V -> W.
Variables (f:X->U) (D:X->Hom X V).

(** Source for [kernel_convolution_differential_family_exists]: Federer
    5.2.7, p. 542, the convolved kernel derivatives. Each direction
    has its original vector integral. Linearity in the direction is
    obtained by the reflected formula and the existing input rule. *)
Theorem kernel_convolution_differential_family_exists (r M:R) :
  norm_bounded_bilinear NU NV NW B -> 0<=M -> (forall x, NU (f x)<=M) ->
  (forall x, r<N x -> f x=0) ->
  is_separable_normed_space hNU -> is_separable_normed_space hNV ->
  is_separable_normed_space hNW -> is_complete_metric_space (real_norm_metric_space hNW) ->
  is_measure_measurable_function mu (partial_function_total (fun x=>(f x:real_norm_metric_space hNU))) ->
  (forall v, @is_locally_integrable_vector_field R X V N NV hN hNV mu (fun x=>D x v)) ->
  exists A:X->Hom X W, forall v, is_bilinear_kernel_convolution hNW B
    f (fun x=>D x v) (fun x=>A x v).
Proof.
move=>hB hM hBound hOff hSepU hSepV hSepW hComplete hMeas hLocal.
pose rev v u := B u v.
have hRev : bilinear rev := conj hB.1.2 hB.1.1.
have hExists (v:X) : exists g, is_bilinear_kernel_convolution hNW rev (fun x=>D x v) f g.
  have [g hg] := @bilinear_kernel_convolution_exists R m U V W NU NV NW hNU hNV hNW
    B hB f (fun x=>D x v) r M hM hBound hOff hSepU hSepV hSepW hComplete hMeas (hLocal v).
  exists g=>x.
  exact: (@bilinear_kernel_convolution_alternate_integral R m U V W NW hNW
    B f (fun x=>D x v) g hSepW hg x).
have [A hA] := @kernel_convolution_input_linear_differential R m V U W NW hNW rev f D hRev hExists.
exists A=>v x.
exact: (@bilinear_kernel_convolution_alternate_integral R m V U W NW hNW
  rev (fun x=>D x v) f (fun x=>A x v) hSepW (hA v) x).
Qed.
End KernelDifferentialFamily.
