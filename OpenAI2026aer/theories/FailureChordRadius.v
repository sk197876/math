(** OpenAI (2026), Lemma 7.2. The differential of the squared chord. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormOperatorNormUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialBilinearProduct
  NormDifferentialLocal NormDifferentialDirectional RelativeClassUP
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities EuclideanHomOperator
  FiniteCoordinates TangentConeUP NormalConeUP EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardHomInnerProduct AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity.
From OpenAI2026aer Require Import NearestTube TangentTensor OperatorCalculus.
From Federer Require Import AdjointLaws EuclideanAdjoint EuclideanAdjointBound EuclideanRelativeExtension
  ProductInnerDifferential NormDifferentialSubtraction.
From OpenAI2026aer Require Import NearestDifferential.

From OpenAI2026aer Require Import TangentRegularity ShapeTrace LiftField InwardAffine TensorDerivative LiftNormal RadiusSquare RadialField ProjectedRadius.
From MK2 Require Import HeightCurvatureSecondForm HeightProjectorPairings.

From Federer Require Import CompactFiniteCover SubmanifoldCoordinateSystems
  NormDifferentialScalarProduct NormRegularityBilinear InnerNormTopologyAdapters
  NormBoundedLinearTopology NormClassZeroTopology NormMetric
  SmoothZeroExtension ContinuousMultilinearSealed EuclideanClosedSupportTubeNorm.
From Allard Require Import AllardRadialSmoothLocalisation AllardOrthogonalProjectors AllardFiniteMeanCurvature.
From Federer Require Import RealMetricBackground ScalarCoefficients.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureChordRadius.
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
Variables (c : E).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation rho y := (N (y-c)).
Local Notation u y := ((rho y)^-1 *: tau y (y-c)).
Local Notation s := (fun y : X => (rho y)^+2).
Variable k : R.
Variable U : set X.
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Local Notation surface := (aer_tube_manifold tube).

(** Source for [aer_failure_chord_radius]: blueprint ce:failed,
    eq:ce:limitidentities. The squared distance is smooth
    also at the centre, where the direction is zero. *)
Lemma aer_failure_chord_radius :
    exists Ds : E -> Hom E R^o, is_norm_class_one_field N abs setT s Ds /\
      forall y v, S y -> Tan y v -> Ds y v = 2* rho y* B (u y) v.
Proof.
have [cs val] := @aer_radius_square_smooth R n c.
have [Ds ds] := (@norm_class_firstP R E R^o N abs GN GA setT s).1 (cs 1%N).
exists Ds; split=> // y v sy tv.
have [L [dl rule]] := val y.
have same : rho y *: u y = tau y (y-c).
  rewrite scalerA.
  case: (eqVneq (y-c) 0)=> [eqn|ne]; first by rewrite eqn (lin0 (hom_linear _)) scaler0.
  have nz : rho y != 0 by rewrite inner_norm_eq0.
  by rewrite mulfV // scale1r.
rewrite (norm_differential_unique GN GA (norm_class_one_differential ds I) dl) rule.
have mul0 : rho y*B (u y) v = B (rho y *: u y) v.
  exact (esym (inner_scalel hB (rho y) (u y) v)).
by rewrite -mulrA mul0 same
  (@mk2_4_2_tangent_projector_self_adjoint R n m S _ surface sy)
  (height_projector_fixed surface sy tv).
Qed.

Variable F : E -> H.
Hypothesis dp : is_norm_class_one_field N N U P F.

(** Source for [aer_failure_chord_projected]: blueprint ce:failed,
    eq:ce:limitidentities. Pull back the squared distance
    along nearest point projection. *)
Theorem aer_failure_chord_projected :
    @aer_squared_radius R n U (fun x => s (P x)) (fun x => rho (P x))
      (fun x => F x (u (P x))).
Proof.
have [Ds [field rule]] := aer_failure_chord_radius.
exact (@aer_projected_radius R n U m S k tube F dp setT s
  (fun y => rho y) (fun y => u y) (fun _ _ => I) (fun _ _ _ => erefl)
  Ds field (fun y v sy _ => rule _ _ sy)).
Qed.
End FailureChordRadius.
