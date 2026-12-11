(** Federer (1969), 5.2.8, p. 542: if K is of class infinity on
    R^m - {0}, then so is each partial derivative D_i K. This is used
    in 5.2.8(5), p. 543, where 5.2.8(3) is applied to D_i K in place
    of K (proof on p. 544). *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom RealNormUP GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm HilbertFormCompactness ContinuousMultilinearUP
  ContinuousMultilinearNorm
  ContinuousMultilinearOne ContinuousMultilinearSealed NormDifferentialUP
  NormRegularity NormRegularityLinearMaps NormRegularityOperations
  NormRegularityDerivativeField NormPartialDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section CriticalKernelDerivativeSmooth.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation punctured := (fun w : X => is_true (w != 0)).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X V N NV hN hNV).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X V N NV hN hNV).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X V N NV hN hNV).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X V N NV hN hNV).

(** Source for [critical_kernel_partial_evaluation_bounded]: Federer
    5.2.8(5), p. 543, with the proof on p. 544, where 5.2.8(3) is
    applied to D_i K; the class calculus is that of 3.1.11, p. 219.
    Evaluation of a one-linear form at the vector e_i is a bounded
    linear map. *)
Lemma critical_kernel_partial_evaluation_bounded (i : 'I_m) :
  norm_bounded_linear (@ZN 1%N) NV
    (@ev 1%N [ffun _ => @coordinate_basis R m i]).
Proof.
exists (N (@coordinate_basis R m i)); split.
  exact: (real_seminorm_nonnegative hN.1).
move=> z.
have hh := multilinear_operator_bound (continuous_multilinear_norm_laws (hZ 1%N) z)
  [ffun _ => @coordinate_basis R m i].
rewrite big_ord1 ffunE in hh.
by rewrite mulrC.
Qed.

(** Source for [critical_kernel_partial_smooth]: Federer 5.2.8(5),
    p. 543, with the proof on p. 544, where 5.2.8(3) is applied to
    D_i K; the setting is that of 5.2.8, p. 542. If K is of class
    infinity on R^m - {0} with partial derivative D_i K = Ki there,
    then Ki is of class infinity on
    R^m - {0}: on that set Ki(a) = DK(a)(e_i), and DK is of class k
    whenever K is of class k+1 (3.1.11, p. 221). *)
Theorem critical_kernel_partial_smooth (i : 'I_m) (K Ki : X -> V) :
  norm_class_all_orders hN hNV punctured K ->
  (forall w, w != 0 -> has_norm_partial_derivative NV K w i (Ki w)) ->
  norm_class_all_orders hN hNV punctured Ki.
Proof.
move=> hK hKi k.
have [G [hG hD]] := norm_class_derivative_field (hK k.+1).
pose L := @ev 1%N [ffun _ => @coordinate_basis R m i].
have hL := @norm_class_postcompose_linear R X (Z 1%N) V N (@ZN 1%N) NV hN
  (continuous_multilinear_norm_is_norm hNV (hZ 1%N)) hNV punctured G L k
  (critical_kernel_partial_evaluation_bounded i) hG.
apply: (norm_class_domain_agreement _ hL)=> a ha.
have hP := norm_differential_partial hN hNV (hD a ha) i.
exact: (norm_partial_derivative_unique hNV hP (hKi a ha)).
Qed.
End CriticalKernelDerivativeSmooth.
