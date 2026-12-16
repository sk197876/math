(** OpenAI (2026), Lemma 7.2. The tangential derivative of the chord. *)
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

From OpenAI2026aer Require Import TangentRegularity ShapeTrace LiftField InwardAffine TensorDerivative LiftNormal VariationContinuity.
From MK2 Require Import HeightCurvatureSecondForm HeightProjectorPairings.

From Federer Require Import CompactFiniteCover SubmanifoldCoordinateSystems
  NormDifferentialScalarProduct NormRegularityBilinear InnerNormTopologyAdapters
  NormBoundedLinearTopology NormClassZeroTopology NormMetric
  SmoothZeroExtension ContinuousMultilinearSealed EuclideanClosedSupportTubeNorm.
From Allard Require Import AllardRadialSmoothLocalisation AllardOrthogonalProjectors AllardFiniteMeanCurvature.
From KolasinskiMenne2017 Require Import ProjectionDerivativePairing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureChordPair.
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
Variables (G : E -> H) (D : E -> J) (c : E).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation Z := (fun x : E => G x (x-c)).
Hypotheses (dg : is_norm_class_one_field N ON setT G D)
  (eqg : forall x, S x -> G x = tau x)
  (surface : @is_euclidean_submanifold R n m 2 S).
Variables (Xi : E -> J) (DZ : E -> H).
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (rule : forall x v, S x -> DZ x v = D x v (x-c)+tau x v).
Local Notation G0 := (@aer_horizontal_test R n m S DZ).
Local Notation normal x := (x-c-tau x (x-c)).
Local Notation hb := (inner_bilinear hB).

(** Source for [aer_failure_chord_pair]: blueprint ce:failed,
    eq:ce:limitidentities. The deviation of the covariant
    derivative from the identity is the second fundamental
    form paired with the normal component of the chord. *)
Lemma aer_failure_chord_pair x v w :
    S x -> B ((G0 x-tau x) v) w = B (Xi x v w) (normal x).
Proof.
move=> sx.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S x surface sx.
have [_ pair] := @km_3_1_projector_differential_pairings R n m S setT G x (D x) b
  surface sx (fun z sz _ => eqg sz) (norm_class_one_differential dg I) form.
have pr := @allard_finite_tangent_projector_rank R n m S 2%N x isT surface sx.
have idem := orthogonal_projector_idempotent pr.
have [_ _ perp _] := form.
have hit u := @aer_tangent_range R n m S surface x u sx.
have normal0 u v0 z : B (b (tau x u) (tau x v0)) (tau x z) = 0.
  by rewrite (inner_symmetric hB); exact (perp _ _ _ (hit u) (hit v0) (hit z)).
rewrite (linB (hom_eval_linear _)) /aer_horizontal_test !hom_compE
  (@rule x _ sx) idem (linD (hom_linear _)) idem addrK
  (orthogonal_projector_symmetric pr) pair idem.
rewrite (normal0 v (x-c) w) add0r (@tensor x sx b form).
by rewrite [in RHS](bilBr hb) (normal0 v w (x-c)) subr0.
Qed.
End FailureChordPair.
