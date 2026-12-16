(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The two terms in the derivative of the shape operator. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ShapeDerivative.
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

(** Source for [aer_tensor_ambient_norm]: blueprint st:setting,
    eq:st:curvature. The tensor projects both arguments onto the
    tangent space before evaluating the second fundamental form. *)
Lemma aer_tensor_ambient_norm y (a v : E) :
  S y -> N (Xi y a v) <= k*N a*N v.
Proof.
move=> sy.
have [_ both _] := @aer_tensor_algebra R n m S surface Xi tensor y sy.
have fixed w : tau y (tau y w) = tau y w.
  exact: (height_projector_fixed surface sy (@aer_tangent_range R n m S surface y w sy)).
have le w : N (tau y w) <= N w :=
  aer_projected_length (aer_tangent_plane surface sy) w.
have k0 := aer_tube_curvature tube.
rewrite -both.
apply: (le_trans (aer_tensor_norm tube tensor sy (fixed a) (fixed v))).
exact: (ler_pM (mulr_ge0 k0 (inner_norm_nonnegative hB _))
  (inner_norm_nonnegative hB _) (ler_wpM2l k0 (le a)) (le v)).
Qed.

Variables (W : set E) (G : E -> J) (x : E) (L : Hom E J) (D : J).
Local Notation y := (P x).
Hypotheses (sw : S `<=` W) (agree : forall w, S w -> Xi w = G w)
  (ux : U x) (dg : has_norm_differential N OJ W G y L)
  (dm : has_norm_differential N ON U M x D).

(** Source for [aer_shape_differential]: blueprint in:frequency,
    after eq:in:heightidentity. Differentiate the identity minus
    the shape operator as an ambient operator field. *)
Theorem aer_shape_differential (v w : E) :
  D v w = -(ad (L (F x v) w) (z x) + ad (Xi y w) (v-F x v)).
Proof.
have into q (uq : U q) := @sw _ (aer_tube_range tube uq).
have df := norm_class_one_differential dp ux.
have ext := @norm_differential_compose_on R E E J N N OJ GN GN GJ U W P G x (F x) L
  into df dg.
have dt := @norm_differential_domain_agreement R E J N OJ GN U
  (fun t => G (P t)) (fun t => Xi (P t)) x (hom_comp L (F x))
  (fun t ut => esym (@agree _ (aer_tube_range tube ut))) ext.
have dz := @mk2_height_displacement_differential R n (closure S) U x (F x) df.
have [bil [C [c0 high]]] := @aer_shape_map_bound R n.
have da := @norm_differential_bilinear_product R E J E H N OJ N ON GN GJ GN GO
  (@aer_shape_map R n) bil C U (fun t => Xi (P t)) z x _ _ c0 high dt dz.
have di := norm_differential_constant GN GO Id (norm_differential_interior df).
have eqn := norm_differential_unique GN GO dm (norm_differential_subtract GN GO di da).
rewrite eqn.
by rewrite !(linB (hom_eval_linear _)) !hom_zeroE sub0r.
Qed.
End ShapeDerivative.
