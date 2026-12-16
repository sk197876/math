(** OpenAI (2026), Lemma 7.2. The quadratic error in the horizontal derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import HomSpaceTopology TensorUP Hom Bilinear RealNormUP NormDifferentialUP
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

From OpenAI2026aer Require Import TangentRegularity ShapeTrace LiftField InwardAffine TensorDerivative LiftNormal VariationContinuity ShapeDerivative FailureChordPair.
From MK2 Require Import HeightCurvatureSecondForm HeightProjectorPairings.

From Federer Require Import CompactFiniteCover SubmanifoldCoordinateSystems
  NormDifferentialScalarProduct NormRegularityBilinear InnerNormTopologyAdapters
  NormBoundedLinearTopology NormClassZeroTopology NormMetric
  SmoothZeroExtension ContinuousMultilinearSealed EuclideanClosedSupportTubeNorm.
From Allard Require Import AllardRadialSmoothLocalisation AllardOrthogonalProjectors.
From Federer Require Import InnerCauchy HomNormBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureChordNorm.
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

Variable U : set X.
Variable k : R.
Hypothesis tube : @aer_nearest_tube R n m S U k.

(** Source for [aer_failure_chord_norm]: blueprint ce:failed,
    eq:ce:limitidentities. The normal part of the chord is
    quadratic in its length. Projecting the differentiated
    chord therefore introduces a quadratic error. *)
Theorem aer_failure_chord_norm x r :
    S x -> N (normal x) <= k* r^+2 ->
    ON (G0 x-tau x) <= k^+2* r^+2.
Proof.
move=> sx small.
have kn := aer_tube_curvature tube.
have nn := mulr_ge0 (sqr_ge0 k) (sqr_ge0 r).
apply: (@hom_operator_norm_least R E E B B hB hB n _ basis _ _ nn).
move=> v.
pose w := (G0 x-tau x) v.
have same : (N w)^+2 = B (Xi x v w) (normal x).
  rewrite inner_norm_sqr.
  exact (@aer_failure_chord_pair R n m S G D c dg eqg surface Xi DZ tensor rule x v w sx).
have high := aer_tensor_ambient_norm tube tensor v w sx.
have le := inner_cauchy_upper hB (Xi x v w) (normal x).
rewrite -same expr2 in le.
have top := le_trans le (ler_pM (inner_norm_nonnegative hB _)
  (inner_norm_nonnegative hB _) high small).
have eqn : k* N v* N w*(k* r^+2) = k^+2* r^+2* N v* N w by ring.
rewrite eqn in top.
case: (ltP 0 (N w))=> wp.
- by rewrite -(ler_pM2r wp).
exact (le_trans wp (mulr_ge0 nn (inner_norm_nonnegative hB _))).
Qed.
End FailureChordNorm.
