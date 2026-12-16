(** OpenAI (2026), Lemma 7.2. Comparison with a vector in the tangent space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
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
From Federer Require Import AdjointLaws EuclideanAdjoint EuclideanAdjointBound EuclideanRelativeExtension
  ProductInnerDifferential NormDifferentialSubtraction.
From OpenAI2026aer Require Import NearestDifferential.

From OpenAI2026aer Require Import TangentRegularity ShapeTrace LiftField InwardAffine TensorDerivative LiftNormal .
From MK2 Require Import HeightCurvatureSecondForm HeightProjectorPairings.

From Federer Require Import CompactFiniteCover SubmanifoldCoordinateSystems
  NormDifferentialScalarProduct NormRegularityBilinear InnerNormTopologyAdapters
  NormBoundedLinearTopology NormClassZeroTopology NormMetric
  SmoothZeroExtension ContinuousMultilinearSealed EuclideanClosedSupportTubeNorm.
From Allard Require Import AllardRadialSmoothLocalisation AllardOrthogonalProjectors AllardFiniteMeanCurvature.
From Federer Require Import InnerCauchy.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureChordNearest.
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

(** Source for [aer_failure_chord_nearest]: blueprint ce:failed,
    eq:ce:limitidentities. The tangent approximation obtained
    by differentiating the graph can be used in place of
    orthogonal projection in the upper bound. *)
Lemma aer_failure_chord_nearest x v w :
    @is_euclidean_submanifold R n m 2 S -> S x -> Tan x w ->
    N (v-tau x v) <= N (v-w).
Proof.
move=> surface sx tw.
pose u := v-tau x v.
have pr := @allard_finite_tangent_projector_rank R n m S 2%N x isT surface sx.
have zero : tau x u = 0 by rewrite /u (linB (hom_linear _))
  (orthogonal_projector_idempotent pr) subrr.
have fixed := height_projector_fixed surface sx tw.
have vanish : B w u = 0.
  by rewrite -fixed (orthogonal_projector_symmetric pr) zero (bil0r (inner_bilinear hB)).
have same : (N u)^+2 = B (v-w) u.
  rewrite inner_norm_sqr {1}/u !(bilBl (inner_bilinear hB)) vanish.
  by rewrite (orthogonal_projector_symmetric pr) zero (bil0r (inner_bilinear hB)).
have high := inner_cauchy_upper hB (v-w) u.
rewrite -same expr2 in high.
case: (ltP 0 (N u))=> pos.
- by rewrite -(ler_pM2r pos).
exact (le_trans pos (inner_norm_nonnegative hB _)).
Qed.
End FailureChordNearest.
