(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The norm of the derivative of the shape operator. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormOperatorNormUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialBilinearProduct
  NormDifferentialLocal NormDifferentialDirectional RelativeClassUP
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities EuclideanHomOperator
  FiniteCoordinates TangentConeUP NormalConeUP EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity.
From OpenAI2026aer Require Import NearestTube TangentTensor OperatorCalculus.
From Federer Require Import EuclideanAdjoint EuclideanAdjointBound EuclideanRelativeExtension
  ProductInnerDifferential NormDifferentialSubtraction.
From OpenAI2026aer Require Import NearestDifferential.
From Federer Require Import NormClassHigherOperatorInverseField ContinuousMultilinearUP
  ContinuousMultilinearSealed HomOperatorNorm HomNormBound HomSpaceTopology InnerCauchy.
From OpenAI2026aer Require Import LiftField ShapeInverse.
From Federer Require Import AdjointLaws NormDifferentialBilinearProduct
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialFiniteCalculus
  NormDifferentialDirectional HomInner.
From OpenAI2026aer Require Import ShapeField LiftNormal LiftCurvature.
From MK2 Require Import HeightProjectorPairings HeightCurvatureSecondForm.
From OpenAI2026aer Require Import ShapeTrace HeightVectorBounds ShapeTube.
From OpenAI2026aer Require Import ShapeDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShapeBound.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation OJ := (@mk2_height_second_operator_norm R n).
Local Notation GJ := (@mk2_height_second_operator_norm_is_norm R n).
Local Notation swap := (@mk2_height_swap_linear R n).
Local Notation iota := (@coordinate_basis R n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation X := (inner_metric_space hB).
Local Notation ad := (@euclidean_adjoint R n).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation hb := (inner_bilinear hB).
Variable S : set X.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Variable U : set X.
Variable k : R.
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation z := (fun x : X => x-P x).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Variable Xi : E -> J.
Hypothesis tensor : @aer_reference_tensor R n m S Xi.
Local Notation surface := (aer_tube_manifold tube).
Local Notation A := (fun x : X => aer_shape_map (Xi (P x)) (z x)).
Local Notation M := (fun x : X => Id-A x).
Variable F : E -> H.
Hypothesis dp : is_norm_class_one_field N N U P F.
Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (curv : @aer_tensor_derivative_bound R n S k Xi).

(** Source for [aer_nearest_lengths]: blueprint lt:new-nearest,
    item:lt:np:differential. *)
Lemma aer_nearest_lengths x (v : E) :
  U x -> N (F x v) <= 2*N v /\ N (v-F x v) <= 3*N v.
Proof.
move=> ux.
have bound := le_trans (hom_operator_norm_bound hB hB basis (F x) v)
  (ler_wpM2r (inner_norm_nonnegative hB v)
    (aer_nearest_norm tube ux (norm_class_one_differential dp ux))).
split=> //; apply: (le_trans (inner_norm_triangle hB _ _)).
by rewrite inner_normN; lra.
Qed.

(** Source for [aer_shape_derivative_bound]: blueprint in:frequency,
    after eq:in:heightidentity. The factor involving the derivative
    of the tensor contains the normal displacement. *)
Theorem aer_shape_derivative_bound x (D : J) :
  U x -> has_norm_differential N ON U M x D ->
  forall v w, N (D v w) <= 4*k*N v*N w.
Proof.
move=> ux dm v w.
have sy := aer_tube_range tube ux.
have [W [G [sw cg agree]]] := aer_tensor_extension_near_surface tube high tensor.
have [L dl] := (norm_class_firstP GN GJ W G).1 cg.
have dg := norm_class_one_differential dl (sw _ sy).
rewrite (aer_shape_differential tube dp sw agree ux dg dm v w) inner_normN.
apply: (le_trans (inner_norm_triangle hB _ _)).
have tan := @aer_nearest_tangent R n m S U k tube x (F x)
  (norm_class_one_differential dp ux) v.
have bound := @curv W G (P x) (L (P x)) sy (fun t st _ => agree t st)
  dg (F x v) tan w.
have k0 := aer_tube_curvature tube.
have w0 := inner_norm_nonnegative hB w.
have v0 := inner_norm_nonnegative hB v.
have z0 := inner_norm_nonnegative hB (z x).
have d0 := mulr_ge0 (mulr_ge0 (sqr_ge0 k) (inner_norm_nonnegative hB (F x v))) w0.
have first := @euclidean_adjoint_same_bound R n (L (P x) (F x v) w)
  _ d0 bound (z x).
have second := @euclidean_adjoint_same_bound R n (Xi (P x) w)
  _ (mulr_ge0 k0 w0) (fun u => aer_tensor_ambient_norm tube tensor w u sy) (v-F x v).
have [fv dz] := aer_nearest_lengths v ux.
have thin := aer_tube_thin tube ux.
have short := ler_wpM2r (mulr_ge0 (mulr_ge0 k0 v0) w0) thin.
have small := ler_wpM2r (mulr_ge0 w0 z0) (ler_wpM2l (sqr_ge0 k) fv).
have last := ler_wpM2l (mulr_ge0 k0 w0) dz.
apply: (le_trans (lerD first second)).
by nra.
Qed.
End ShapeBound.
