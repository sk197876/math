(** MK2, Lemma 7.6. Scalar evaluations of the actual first
    differential of a smooth map are smooth. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm HilbertFormCompactness RealNormUP NormRegularity NormRegularityOperations
  NormRegularityLinearMaps NormRegularityDerivativeField
  NormClassOneUP NormDifferentialUP NormDifferentialDirectional
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne ContinuousMultilinearNorm
  ContinuousMultilinearEvaluationBound FiniteCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ScalarDerivativeFields.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation GX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X R^o NX NS GX GS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X R^o NX NS GX GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X R^o NX NS GX GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j X R^o NX NS GX GS).

Lemma mk2_7_6_scalar_derivative_evaluation (U : set X) (f : X -> R^o)
    (D : X -> Hom X R^o) (v : X) j :
  norm_class GX GS U f j.+1 ->
  (forall x, U x -> has_norm_differential NX NS U f x (D x)) ->
  norm_class GX GS U (fun x => D x v) j.
Proof.
move=> hf hD.
have [A [hA hDiff]] := @norm_class_derivative_field R X R^o NX NS GX GS U f j hf.
pose hA1 := continuous_multilinear_norm_is_norm GS (hZ 1%N).
pose t := [ffun _ : 'I_1 => v].
have hb := continuous_multilinear_evaluation_bounded GX (hZ 1%N) t.
have h := @norm_class_postcompose_linear R X (Z 1%N) R^o NX (ZN 1%N) NS
  GX hA1 GS U A (ev 1%N t) j hb hA.
apply: norm_class_domain_agreement _ h=> x hx.
have he := norm_differential_unique GX GS (hDiff x hx) (hD x hx).
by change (continuous_multilinear_one_operator (hZ 1%N) (A x) v=D x v); rewrite he.
Qed.
End ScalarDerivativeFields.
