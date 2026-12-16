(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The inverse of the identity minus the shape operator
    applied to a tangent field. *)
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
From MK2 Require Import HeightProjectorPairings HeightCurvatureSecondForm.
From OpenAI2026aer Require Import ShapeTrace HeightVectorBounds ShapeTube.
From OpenAI2026aer Require Import ShapeDerivative.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardOrthogonalProjectors.
From OpenAI2026aer Require Import ShapeBound VariationContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialInverse.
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

(** Source for [aer_inverse_radial_identity]: blueprint in:frequency,
    after eq:in:heightidentity. The nearest point differential
    inverts M on tangent vectors. *)
Lemma aer_inverse_radial_identity x : U x -> M x (V x) = Z0 x.
Proof.
move=> ux; have sy := aer_tube_range tube ux.
have [_ _ inv] := aer_shape_tube_value tube tensor dp ux.
by rewrite inv (height_projector_fixed surface sy (@tang _ sy)).
Qed.

(** Source for [aer_inverse_radial_class]: blueprint in:frequency,
    after eq:in:heightidentity. Differentiability holds on the
    central fibre as well. *)
Theorem aer_inverse_radial_class :
  exists Y : E -> H, is_norm_class_one_field N N U V Y.
Proof.
have [L [_ cl inv]] := aer_shape_tube_inverse tube tensor dp high.
have cf := (@norm_class_firstP R E E N N GN GN setT Z).2 (ex_intro _ _ field).
have cp := (aer_nearest_class_one tube).1.
have cz := @norm_class_compose_on R E E E N N N GN GN GN U setT P Z 1 (fun _ _ => I) cp cf.
have cv := @aer_class_apply R E E N N GN GN ON GO (@aer_endomorphism_norm R n)
  E N GN U L Z0 1 cl cz.
apply: (norm_class_firstP GN GN U V).1.
apply: (norm_class_domain_agreement _ cv)=> x ux.
by rewrite -{1}(aer_inverse_radial_identity ux) (inv _ ux).1.
Qed.

Variable Y : E -> H.
Hypothesis dy : is_norm_class_one_field N N U V Y.

(** Source for [aer_inverse_radial_differential]: blueprint
    in:frequency, after eq:in:heightidentity. Differentiate the
    equation M V = Z composed with the projection. *)
Theorem aer_inverse_radial_differential x : U x ->
  exists D : J, has_norm_differential N ON U M x D /\
    forall v, D v (V x) + M x (Y x v) = DZ (P x) (F x v).
Proof.
move=> ux.
have [L [cm _ _]] := aer_shape_tube_inverse tube tensor dp high.
have [DM dM] := (norm_class_firstP GN GO U M).1 cm.
have dm := norm_class_one_differential dM ux.
exists (DM x); split=> //.
have [B0 [db eval]] := @aer_apply_differential R E E N N GN GN ON GO
  (@aer_endomorphism_norm R n) E N GN U M V x _ _ dm (norm_class_one_differential dy ux).
have comp := @norm_differential_compose_on R E E E N N N GN GN GN U setT P Z x
  (F x) (DZ (P x)) (fun _ _ => I) (norm_class_one_differential dp ux)
  (norm_class_one_differential field I).
have same := @norm_differential_domain_agreement R E E N N GN U _ Z0 x B0
  (fun t ut => aer_inverse_radial_identity ut) db.
by move=> v; rewrite -eval (norm_differential_unique GN GN same comp) hom_compE.
Qed.
End RadialInverse.
