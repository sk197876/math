(** Federer (1969), 5.2.7, p. 542, comparison with 4.1.2:
    the first differentiation rule for a smooth compact kernel. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP NormRegularity
  NormBoundedBilinearUP ContinuousMultilinearBilinearLift
  VectorDaniellHypotheses EuclideanLebesgueDimensions
  LocallyIntegrableVectorFieldUP EssentialKernelConvolutionUP EssentialKernelConvolutionExistence
  EssentialKernelInputDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SmoothKernelDifferential.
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
Variables (f : X -> U) (K : X -> V) (g : X -> W).
Variables (D : X->Hom X V) (A : X->Hom X W).

(** Source for [kernel_convolution_smooth_kernel_first_differential]:
    Federer 5.2.7, p. 542, the first kernel derivative assertion for
    a smooth compact kernel. The alternate integral interchanges the
    roles of the arguments in the smooth-input differential rule. *)
Theorem kernel_convolution_smooth_kernel_first_differential r :
  norm_bounded_bilinear NU NV NW B ->
  (forall z, r<N z -> K z=0) ->
  (forall z, r<N z -> D z=0) ->
  norm_class hN hNV setT K 1%N ->
  (forall z, has_norm_differential N NV setT K z (D z)) ->
  @is_locally_integrable_vector_field R X U N NU hN hNU mu f ->
  is_separable_normed_space hNW ->
  is_bilinear_kernel_convolution hNW B f K g ->
  (forall v, is_bilinear_kernel_convolution hNW B f (fun z=>D z v) (fun z=>A z v)) ->
  forall x, has_norm_differential N NW setT g x (A x).
Proof.
move=>hB hOff hDOff hClass hD hF hSep hConv hA.
pose rev v u := B u v.
have hRev : norm_bounded_bilinear NV NU NW rev := norm_bounded_bilinear_flip hB.
have hRevConv : is_bilinear_kernel_convolution hNW rev K f g.
  move=>x; exact: (@bilinear_kernel_convolution_alternate_integral R m U V W NW hNW B f K g hSep hConv x).
have hRevD v : is_bilinear_kernel_convolution hNW rev (fun z=>D z v) f (fun z=>A z v).
  move=>x; exact: (@bilinear_kernel_convolution_alternate_integral R m U V W NW hNW B
    f (fun z=>D z v) (fun z=>A z v) hSep (hA v) x).
exact: (@kernel_convolution_input_first_differential R m V U W NV NU NW hNV hNU hNW
  rev K f g D A r hRev hOff hDOff hClass hD hF hRevConv hRevD).
Qed.
End SmoothKernelDifferential.
