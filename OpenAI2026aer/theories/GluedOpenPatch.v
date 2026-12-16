(** OpenAI (2026), Proposition 7.3. Tensors on relatively open patches before the choice of a tube *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormOperatorNormUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialBilinearProduct
  NormDifferentialLocal NormDifferentialDirectional RelativeClassUP
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities EuclideanHomOperator
  FiniteCoordinates TangentConeUP NormalConeUP EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardHomInnerProduct AllardOrthogonalProjectors.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity.
From OpenAI2026aer Require Import NearestTube TangentTensor OperatorCalculus.
From Federer Require Import EuclideanAdjoint EuclideanAdjointBound EuclideanRelativeExtension
  ProductInnerDifferential NormDifferentialSubtraction.
From OpenAI2026aer Require Import NearestDifferential.

From OpenAI2026aer Require Import TangentRegularity ShapeTrace LiftField.
From MK2 Require Import HeightCurvatureSecondForm HeightProjectorPairings.

From Federer Require Import InnerCauchy NormDifferentialFiniteCalculus
  OrthonormalFamilies.
From KolasinskiMenne2017 Require Import SecondFormNorm.
From MK2 Require Import ShapeOperatorContraction.
From OpenAI2026aer Require Import TensorDerivative Codazzi TensorTrace MeanField RelativeDerivative.

From OpenAI2026aer Require Import LiftCurvature.
From Federer Require Import TangentConeLocal NormLinearDomainLaws NormOpenDomainLaws
  NormClassOneRestriction NormMetric InnerNormTopologyAdapters.
From OpenAI2026aer Require Import ChartRestriction InwardOpenSurface.
From Federer Require Import NormBoundedLinearTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedOpenPatch.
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
Variable S : set X.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation Nor y := (inner_normal_cone N B S y).

Variable Xi : E -> J.

Variable D : E -> H.
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (tensor : @aer_reference_tensor R n m S Xi)
  (der : @aer_tangential_derivative R n m S (aer_mean_field Xi) D).


(** Source for [aer_glued_projector]: blueprint ce:center and
    st:manifold. Two representations with the same tangent cone
    have the same tangent projector at their common point. *)
Lemma aer_glued_projector (T : set X) (x : X) :
  @is_euclidean_submanifold R n m 2 T ->
  S x -> T x -> norm_tangent_cone N T x = Tan x ->
  @allard_finite_tangent_projector R n m T x = tau x.
Proof.
move=> regular sx tx same.
have [_ [F [eqn pr]]] := @allard_finite_tangent_projector_specification R n m
  S 2%N x isT surface sx.
apply: (@allard_finite_tangent_projector_unique R n m T x _ _
  (@allard_finite_tangent_projector_specification R n m T 2%N x isT regular tx)).
split=> //; exists F; split=> //.
by rewrite same.
Qed.

Variable W : set X.
Hypothesis ow : open W.
Local Notation T := (S `&` W).

(** Source for [aer_glued_restrict_fields]: blueprint ce:center,
    eq:ce:geometry. The open restriction preserves the reference
    tensor and the tangential derivative of its trace, before any
    curvature constant or tube has been chosen. *)
Theorem aer_glued_restrict_fields :
  @aer_reference_tensor R n m T Xi /\
  @aer_tangential_derivative R n m T (aer_mean_field Xi) D.
Proof.
have same x (tx : T x) := aer_glued_projector (aer_open_submanifold surface ow) tx.1 tx
  (@aer_inward_open_tangent R n S W ow x tx.2).
split.
- move=> x tx f form v w.
  rewrite (same x tx).
  exact (@tensor x tx.1 f (@aer_inward_open_form R n S W ow x f tx.2 form) v w).
move=> A g x L tx agree diff.
rewrite (same x tx).
have wx := (norm_domain_interior_neighbourhood GN W x).2 (open_nbhs_nbhs (conj ow tx.2)).
have inside := norm_domain_intersection_interior (norm_differential_interior diff) wx.
apply: (@der (A `&` W) g x L tx.1 _ (norm_differential_restrict (@subIsetl X A W) inside diff)).
by move=> y sy [ay wy]; exact (agree y (conj sy wy) ay).
Qed.
End GluedOpenPatch.
