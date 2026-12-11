(** Federer (1969), 5.2.7, p. 542: convolution of a bounded
    measurable vector field of compact support with an essentially
    homogeneous endomorphism-valued kernel. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness FiniteCoordinates FiniteNormMetricPolish
  HomSpaceTopology HomSpaceNormTopology RealNormUP NormMetric NormClassOneUP
  NormClassZeroWhole NormCompactFunctionBound NormBoundedBilinearUP
  PartialFunctionBasic MeasurableFunctionUP EuclideanLebesgueDimensions
  EssentialHomogeneityUP EssentialKernelLocalIntegral EssentialKernelConvolutionUP
  EssentialKernelConvolutionExistence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EssentialOperatorKernel.
Variable R : realType.
Variables m q : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R q).
Local Notation N := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R q)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R q)).
Local Notation Z := (Hom Y Y).
Local Notation NZ := (hom_operator_norm (@euclidean_inner_productP R q)
  (@euclidean_inner_productP R q) (@coordinate_basisP R q)).
Local Notation hNZ := (hom_operator_norm_real_norm (@euclidean_inner_productP R q)
  (@euclidean_inner_productP R q) (@coordinate_basisP R q)).
Local Notation apply_operator := (fun (u:Y) (z:Z)=>z u).

(** Source for [euclidean_kernel_evaluation_bound]: Federer 5.2.7,
    p. 542, the first displayed convolution estimate. Evaluation is
    bilinear and has bound one for the operator norm of 1.7.6, p. 33. *)
Lemma euclidean_kernel_evaluation_bound : norm_bounded_bilinear NY NZ NY apply_operator.
Proof.
split.
- split.
  + move=>z a u v; exact: (linearP (hom_as_linear z) a u v).
  + by move=>u a z w; rewrite hom_addE hom_scaleE.
- exists 1; split; first exact: ler01.
  move=>u z; rewrite mul1r mulrC; exact: hom_operator_norm_bound.
Qed.

(** Source for [essential_operator_kernel_convolution_exists]: Federer
    5.2.7, p. 542, the formula defining the convolution with a smooth
    essentially homogeneous kernel of degree greater than -m. Here q
    denotes the dimension n-m of the vector values in the book. *)
Theorem essential_operator_kernel_convolution_exists degree (K:X->Z) (f:X->Y) :
  (0<m)%N -> 0<m%:R+degree ->
  norm_class_zero N NZ (fun x=>is_true (x!=0)) K ->
  @is_essentially_homogeneous_kernel R X Z N degree K ->
  is_measure_measurable_function (@euclidean_lebesgue_measure R m)
    (partial_function_total (fun x=>(f x:real_norm_metric_space hNY))) ->
  (exists M:R, 0<=M /\ forall x, NY (f x)<=M) ->
  (exists C:set (real_norm_metric_space hN), compact C /\ forall x, ~C x -> f x=0) ->
  exists g, is_bilinear_kernel_convolution hNY apply_operator f K g.
Proof.
move=>hDim hDegree hContinuous hHomogeneous hMeas [M [hM hBound]] [C [hC hOff]].
have hIdentity : norm_class_zero N N setT (fun x:X=>x).
  apply: (@norm_continuous_whole_class_zero R X X N N hN hN (fun x=>x)).
  by move=>x; exact:cvg_id.
have [radius [_ hRadius]] := @norm_class_zero_compact_bounded R X X N N hN hN
  setT C (fun x=>x) hC (fun _ _=>Logic.I) hIdentity.
have hOutside x : radius<N x -> f x=0.
  move=>hx; apply: hOff=> hxC; by move: (hRadius x hxC); rewrite (lt_geF hx).
have hLocal := @essential_kernel_compact_norm_integral R m Z NZ hNZ degree K
  hDim hDegree hContinuous hHomogeneous.
have [k [basis hBasis]] := hom_space_finite_basis (@coordinate_basisP R q) (@coordinate_basisP R q).
have hSepY := @finite_norm_metric_separable R Y NY hNY q (@coordinate_basis R q) (@coordinate_basisP R q).
have hSepZ := @finite_norm_metric_separable R Z NZ hNZ k basis hBasis.
have hComplete := @finite_norm_metric_complete R Y NY hNY q (@coordinate_basis R q) (@coordinate_basisP R q).
exact: (@bilinear_kernel_convolution_exists R m Y Z Y NY NZ NY hNY hNZ hNY
  apply_operator euclidean_kernel_evaluation_bound f K radius M
  hM hBound hOutside hSepY hSepZ hSepY hComplete hMeas hLocal).
Qed.
End EssentialOperatorKernel.
