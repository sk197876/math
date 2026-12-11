(** Federer (1969), 5.2.7, p. 542: the original vector integrals of
    the input differential assemble into a linear differential candidate. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom TensorUP GrassmannAbbreviations RealNormUP NormMetric
  EuclideanLebesgueDimensions PartialFunctionBasic MeasureVectorIntegralUP
  TotalVectorIntegralArithmetic EssentialKernelConvolutionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section InputLinearDifferential.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variables U V W : lmodType R.
Variable NW : W -> R.
Hypothesis hNW : is_real_norm NW.
Variable B : U -> V -> W.
Variable K : X -> V.
Variable D : X -> Hom X U.

(** Source for [kernel_convolution_input_linear_differential]: Federer
    5.2.7, p. 542, the last display, with derivatives of order one.
    Linearity of actual convolution values for the differentiated input
    follows from bilinearity and uniqueness of the vector integral. *)
Theorem kernel_convolution_input_linear_differential :
  bilinear B ->
  (forall v, exists g, is_bilinear_kernel_convolution hNW B (fun z=>D z v) K g) ->
  exists A : X -> Hom X W, forall v,
    is_bilinear_kernel_convolution hNW B (fun z=>D z v) K (fun z=>A z v).
Proof.
move=>hLinear hExists.
have [F hF] := choice hExists.
have hInput (x:X) : linear (fun v:X=>F v x).
  move=>c v w.
  have hv := @total_vector_integral_scale R X W NW hNW mu hm
    (fun t=>B (D (x-t) v) (K t)) (F v x) c (hF v x).
  have hsum := @total_vector_integral_add R X W NW hNW mu hm
    (fun t=>c*:B (D (x-t) v) (K t)) (fun t=>B (D (x-t) w) (K t))
    (c*:F v x) (F w x) hv (hF w x).
  have hEq : (fun t:X=>B (D (x-t) (c*:v+w)) (K t)) =
      (fun t:X=>c*:B (D (x-t) v) (K t)+B (D (x-t) w) (K t)).
    apply: funext=>t.
    have -> : D (x-t) (c*:v+w)=c*:D (x-t) v+D (x-t) w by rewrite linearP.
    exact: (hLinear.1 (K t)).
  have hI := hF (c*:v+w) x.
  rewrite hEq in hI.
  exact: (@measure_vector_integral_unique R X W NW hNW mu _ _ _ hI hsum).
pose A x := @HomMap R X W (fun v=>F v x) (introT (asboolP _) (hInput x)).
exists A=>v x; exact: hF v x.
Qed.
End InputLinearDifferential.
