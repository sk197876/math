(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The shape operator and its inverse along the projection. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShapeTube.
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

(** Source for [aer_shape_tube_class]: blueprint lt:new-lift,
    eq:lt:lift:scalar. Compose an extension of the tensor with
    the nearest point projection. *)
Theorem aer_shape_tube_class :
  @is_euclidean_submanifold R n m 3 S -> norm_class GN GO U A 1%N.
Proof.
move=> high.
have [W [G [sw cg agree]]] := aer_tensor_extension_near_surface tube high tensor.
have [cp cz] := aer_nearest_class_one tube.
have ct : norm_class GN GJ U (fun x => Xi (P x)) 1%N.
  have into x (ux : U x) := sw _ (aer_tube_range tube ux).
  have ext := @norm_class_compose_on R E E J N N OJ GN GN GJ U W P G 1 into cp cg.
  apply: (norm_class_domain_agreement _ ext)=> x ux.
  exact: esym (agree _ (aer_tube_range tube ux)).
exact: (@norm_class_bilinear R E J E H N OJ N ON GN GJ GN GO U _ _ _ 1
  (@aer_shape_map_bound R n) ct cz).
Qed.

Variable F : E -> H.
Hypothesis dp : is_norm_class_one_field N N U P F.

(** Source for [aer_shape_tube_value]: blueprint lt:new-nearest,
    item:lt:np:differential. Identify the shape map with the
    operator in the differential formula. *)
Theorem aer_shape_tube_value x : U x ->
  [ /\ ON (A x) <= k*N (z x), 2*ON (A x) <= 1 &
    forall v, M x (F x v) = tau (P x) v ].
Proof.
move=> ux; have sy := aer_tube_range tube ux.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S (P x) surface sy.
have [D [L [_ _ _ pair [curvature small _ inv formula]]]] :=
  @aer_nearest_differential R n m S U k tube x ux (F x)
    (norm_class_one_differential dp ux) b form.
have same : A x = D.
  apply: hom_ext=> v; apply: (inner_vectors_ext hB)=> w.
  change (B w (ad (Xi (P x) v) (z x)) = B w (D v)).
  by rewrite euclidean_adjoint_pairing (inner_symmetric hB w (D v)) pair
    (@tensor _ sy b form).
have [/andP[_ ck] _] := aer_tube_form_norm tube ux form.
rewrite same; split=> //.
- exact: (le_trans curvature (ler_wpM2r (inner_norm_nonnegative hB _) ck)).
by move=> v; rewrite formula hom_compE inv.
Qed.

(** Source for [aer_shape_tube_inverse]: blueprint lt:new-nearest,
    item:lt:np:differential, and in:frequency,
    after eq:in:heightidentity. *)
Theorem aer_shape_tube_inverse :
  @is_euclidean_submanifold R n m 3 S ->
  exists L : E -> H, [ /\ norm_class GN GO U M 1%N, norm_class GN GO U L 1%N &
    forall x, U x -> cancel (M x) (L x) /\ cancel (L x) (M x) ].
Proof.
move=> high.
have small x (ux : U x) : 2*ON (A x) <= 1 by have [_ h _] := aer_shape_tube_value ux.
have [L [cm [cl inv]]] := aer_shape_inverse_class (aer_shape_tube_class high) small.
by exists L.
Qed.
End ShapeTube.
