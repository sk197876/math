(** OpenAI (2026), Lemma 7.2. The test field on the minimal graph. *)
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

From OpenAI2026aer Require Import TangentRegularity ShapeTrace LiftField InwardAffine TensorDerivative LiftNormal VariationContinuity FailureChordNorm FailureChordDerivative.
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

Section FailureChordField.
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
Variables (Xi : E -> J).
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (kp : 1 <= k)
  (ext : exists (G : E -> H) (D : E -> J),
    is_norm_class_one_field N ON setT G D /\ forall x, S x -> G x = tau x)
  (quadratic : forall x, S x -> N (x-c-tau x (x-c)) <= (rho x)^+2).
Local Notation G0 D := (@aer_horizontal_test R n m S D).
Local Notation normal x := (x-c-tau x (x-c)).

(** Source for [aer_failure_chord_normal]: blueprint ce:failed,
    eq:ce:limitidentities. Keep one factor of the distance
    in the estimate of the normal part. *)
Lemma aer_failure_chord_normal y r :
    S y -> rho y <= r -> N (normal y) <= k* r* rho y.
Proof.
move=> sy yr.
have yn := inner_norm_nonnegative hB (y-c).
apply: le_trans (quadratic sy) _.
by rewrite expr2; apply: (ler_wpM2r yn); exact
  (le_trans yr (ler_peMl (le_trans yn yr) kp)).
Qed.

(** Source for [aer_failure_chord_field]: blueprint ce:failed,
    eq:ce:limitidentities. One field and its derivative work
    at every radius considered at the given centre. *)
Theorem aer_failure_chord_field :
    exists (Z : E -> E) (Y : E -> H), [ /\
      is_norm_class_one_field N N setT Z Y,
      forall x, S x -> Tan x (Z x),
      forall x, S x -> Z x = tau x (x-c) &
      forall x r, S x -> rho x <= r -> ON (G0 Y x-tau x) <= k^+2* r^+2 ].
Proof.
have [G [D [dg agree]]] := ext.
have [Y [field tang rule]] := @aer_failure_chord_derivative R n m S G D c dg agree surface.
exists (fun x => G x (x-c)),Y; split=> //.
- by move=> x sx; rewrite (agree x sx).
move=> x r sx near.
apply: (@aer_failure_chord_norm R n m S G D c dg agree surface Xi Y tensor rule U k tube
  x r sx).
apply: le_trans (aer_failure_chord_normal sx near) _.
have rn := le_trans (inner_norm_nonnegative hB _) near.
by rewrite expr2 mulrA; exact (ler_wpM2l (mulr_ge0 (aer_tube_curvature tube) rn) near).
Qed.
End FailureChordField.
