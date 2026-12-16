(** OpenAI (2026), Lemma 7.2. The derivative of the tangential chord. *)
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
From Allard Require Import AllardRadialSmoothLocalisation AllardOrthogonalProjectors.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureChordDerivative.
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

(** Source for [aer_failure_chord_derivative]: blueprint ce:failed,
    eq:ce:limitidentities. Apply the extended projector
    to the position vector with origin c. *)
Theorem aer_failure_chord_derivative :
    exists DZ : E -> H, [ /\ is_norm_class_one_field N N setT Z DZ,
      forall x, S x -> Tan x (Z x) &
      forall x v, S x -> DZ x v = D x v (x-c)+tau x v ].
Proof.
have cg := (@norm_class_firstP R E H N ON GN GO setT G).2 (ex_intro _ _ dg).
have high v : N (Id v) <= (6/5)* N v.
  apply: (ler_peMl (inner_norm_nonnegative hB v)).
  by lra.
have ct := @aer_inward_affine_class R E N GN Id (-c) setT 1 high
  (fun x hx => (norm_class_continuous cg hx).1).
have field : norm_class GN GN setT Z 1%N :=
  @aer_class_apply R E E N N GN GN ON GO (@aer_endomorphism_norm R n) E N GN
    setT G _ 1 cg ct.
have [DZ dz] := (@norm_class_firstP R E E N N GN GN setT Z).1 field.
exists DZ; split=> //.
- move=> x sx; rewrite (eqg sx).
  exact (@aer_tangent_range R n m S surface x (x-c) sx).
move=> x v sx.
have dt := @aer_inward_affine_differential R E N GN Id (-c) x high.
have [A [da act]] := @aer_apply_differential R E E N N GN GN ON GO
  (@aer_endomorphism_norm R n) E N GN setT G _ x _ _
  (norm_class_one_differential dg I) dt.
by rewrite (norm_differential_unique GN GN (norm_class_one_differential dz I) da)
  act (eqg sx).
Qed.
End FailureChordDerivative.
