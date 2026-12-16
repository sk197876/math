(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The half gradient of the squared base distance. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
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
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardOrthogonalProjectors AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import ShapeBound VariationContinuity.
From OpenAI2026aer Require Import RadialInverse.
From OpenAI2026aer Require Import RadialDerivative.
From OpenAI2026aer Require Import RadialComparison BaseDistance.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HalfGradient.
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
Variables (Z : E -> E) (DZ : E -> H).
Hypotheses (field : is_norm_class_one_field N N setT Z DZ)
  (tang : forall y, S y -> Tan y (Z y)).
Local Notation Z0 := (fun x : X => Z (P x)).
Local Notation V := (fun x : X => F x (Z0 x)).
Local Notation G0 := (@aer_horizontal_test R n m S DZ).
Variables (W : set X) (s rho : X -> R) (u : X -> E).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (zrad : forall y, S y -> W y -> Z y = rho y *: u y).
Local Notation A0 := (fun x : X => rho (P x) *: F x (u (P x))).

(** Source for [aer_radial_field_length]: blueprint in:frequency,
    preceding eq:in:horizontalidentity. *)
Lemma aer_radial_field_length y :
  S y -> W y -> N (Z y) = rho y.
Proof.
move=> sy wy; rewrite (zrad sy wy) inner_normZ.
have [[zero _]|[posr one]] := aer_distance_unit dist sy wy.
- by rewrite zero normr0 mul0r.
by rewrite (ger0_norm (ltW posr)) one mulr1.
Qed.

(** Source for [aer_half_gradient_field]: blueprint in:frequency,
    after eq:in:heightidentity. The derivative estimate holds
    at every point of the tube at which the height is at most r. *)
Theorem aer_half_gradient_field :
  exists Y : E -> H, is_norm_class_one_field N N U A0 Y /\
    forall x r Q, U x -> 0 <= r -> r <= 1 -> 0 <= Q ->
      N (z x) <= r -> s (P x) < r^+2 ->
      ON (G0 (P x)-tau (P x)) <= Q*r^+2 ->
      ON (Y x-tau (P x)) <= (26*k+4*Q)*r.
Proof.
have [Y dy] := aer_inverse_radial_class tube tensor dp high field tang.
have agree x (ux : U x) : V x = A0 x.
  by rewrite (zrad (aer_tube_range tube ux) (aer_distance_domain dist ux))
    (linZ (hom_linear (F x))).
exists Y; split.
- have cv := (@norm_class_firstP R E E N N GN GN U V).2 (ex_intro _ _ dy).
  have ca := @norm_class_domain_agreement R E E N N GN GN U V A0 1 agree cv.
  split; [exact: (norm_class_continuous ca)| | exact: (norm_class_one_continuity dy)].
  move=> x ux.
  exact: (norm_differential_domain_agreement GN agree (norm_class_one_differential dy ux)).
move=> x r Q ux r0 r1 q0 zr inside grad.
have sy := aer_tube_range tube ux.
have wy := aer_distance_domain dist ux.
have base : N (Z (P x)) <= r.
  rewrite (aer_radial_field_length sy wy).
  rewrite (aer_distance_square dist sy wy) in inside; by nra.
exact: (aer_half_gradient_derivative tube tensor dp high curv field tang ux dy
  r0 r1 q0 zr base grad).
Qed.
End HalfGradient.
