(** Federer (1969), 5.2.7, p. 542: convolution pairs a vector field
    with an operator kernel and retains its actual integral values. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import GrassmannAbbreviations RealNormUP NormMetric
  PartialFunctionBasic EuclideanLebesgueDimensions MeasureVectorIntegralUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [is_bilinear_kernel_convolution]: Federer 5.2.7,
    p. 542, the first formula for the convolution. At each point,
    the value is the actual Lebesgue integral of the paired translates.
    The pairing in the book is application of K(w) to the input vector. *)
Definition is_bilinear_kernel_convolution (R : realType) m (U V W : lmodType R)
    (NW : W -> R) (hNW : is_real_norm NW) (B : U -> V -> W)
    (f : R_n R m -> U) (K : R_n R m -> V) (g : R_n R m -> W) : Prop :=
  forall x, is_measure_vector_integral (@euclidean_lebesgue_measure R m)
    (partial_function_total (fun w => (B (f (x-w)) (K w) : real_norm_metric_space hNW))) (g x).
