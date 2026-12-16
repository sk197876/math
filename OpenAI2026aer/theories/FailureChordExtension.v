(** OpenAI (2026), Lemma 7.2. The tangent projection on a compact piece of the graph. *)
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

Section FailureChordExtension.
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

(** Source for [aer_failure_chord_extension]: blueprint ce:failed,
    eq:ce:limitidentities. Extend the tangent projector
    before restricting the surface to the smaller graph. *)
Theorem aer_failure_chord_extension (K : set X) :
    @is_euclidean_submanifold R n m 2 S -> compact K -> K `<=` S ->
    exists (G : E -> H) (D : E -> J),
      is_norm_class_one_field N ON setT G D /\ forall x, K x -> G x = tau x.
Proof.
move=> surface ck ks.
have rel := @aer_tangent_projector_class R n m 0 S surface.
have [W [P [cg [sw agree]]]] :=
  (@euclidean_relative_class_extension R n H ON GO S S tau 1).1 rel.
have ow : @open [the topologicalType of X] W.
  apply/(inner_norm_openP hB W).2; rewrite openE=> z wz.
  exact ((norm_domain_interior_neighbourhood GN W z).1 (norm_class_continuous cg wz).1).
have kw x (kx : K x) := sw x (ks _ kx).
have [chi [dchi [O [C [M [[oo [ko one]] [cc [cw cut]] _ [smo _] _]]]]]] :=
  @allard_radial_smooth_localisation R n W K ow ck kw.
pose u y := chi y *: P y.
have cs := norm_class_open_restriction (fun y (_ : W y) => I)
  (fun y wy => (norm_class_continuous cg wy).1) (smo 1%N).
have cu := @norm_class_scalar_product R E H N ON GN GO W chi P 1 cs cg.
have cl := compact_closed (@metric_hausdorff R _) ((inner_norm_compact_topology_iff hB C).1 cc).
have zero y (_ : W y) (ny : ~ C y) : u y = 0 by rewrite /u (cut y ny).1 scale0r.
pose G := norm_zero_extended_function W u.
have field : norm_class GN GO setT G 1%N.
  exact (norm_class_higher_zero_extension GO
    (fun j => @ContinuousMultilinear.laws R j E H N ON GN GO) cl cw zero cu).
have [D dg] := (@norm_class_firstP R E H N ON GN GO setT G).1 field.
exists G,D; split=> // x kx.
by rewrite /G (norm_zero_extended_function_on _ (kw x kx)) /u
  (one x (ko _ kx)) scale1r -(agree _ (ks _ kx)).2.
Qed.
End FailureChordExtension.
