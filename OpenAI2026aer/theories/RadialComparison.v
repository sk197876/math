(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The half gradient and the horizontal projection. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialComparison.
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
Variable x : X.
Hypothesis ux : U x.
Local Notation y := (P x).
Local Notation L := (tau y).
Local Notation sy := (aer_tube_range tube ux).
Local Notation diff := (norm_class_one_differential dp ux).
Variable Y : E -> H.
Hypothesis dy : is_norm_class_one_field N N U V Y.

(** Source for [aer_projection_deviation]: blueprint lt:new-nearest,
    item:lt:np:differential. Bound the effects of the shape
    operator on the two projections together. *)
Lemma aer_projection_deviation (v : E) :
  N (F x v-M x (L v)) <= 3*k*N (z x)*N v.
Proof.
have [curv0 _ inv] := aer_shape_tube_value tube tensor dp ux.
have same := inv v.
rewrite (linB (hom_eval_linear _)) hom_of_linearE in same.
have diff0 : F x v-M x (L v) = A x (F x v)+A x (L v).
  rewrite (linB (hom_eval_linear _)) hom_of_linearE.
  change (F x v-(L v-A x (L v)) = A x (F x v)+A x (L v)).
  change (F x v-A x (F x v) = L v) in same.
  have e : F x v-L v = A x (F x v) by rewrite -[L v]same subKr.
  by rewrite opprB [A x (L v) - _]addrC addrA e.
rewrite diff0 -(linD (hom_linear (A x))).
have le := aer_projected_length (aer_tangent_plane surface sy) v.
have h : N (F x v+L v) <= 3*N v.
  apply: (le_trans (inner_norm_triangle hB _ _)).
  have [fv _] := aer_nearest_lengths tube dp v ux.
  change (is_true (N (L v) <= N v)) in le.
  by lra.
apply: (le_trans (hom_operator_norm_bound hB hB basis _ _)).
apply: (le_trans (ler_pM (hom_operator_norm_nonnegative _ _ _ _)
  (inner_norm_nonnegative hB _) curv0 h)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_half_gradient_image]: blueprint in:frequency,
    after eq:in:heightidentity. Estimate the derivative before
    applying the inverse of M. *)
Lemma aer_half_gradient_image (r Q : R) (v : E) :
  0 <= r -> r <= 1 -> 0 <= Q -> N (z x) <= r -> N (Z y) <= r ->
  ON (G0 y-L) <= Q*r^+2 ->
  N (M x (Y x v-L v)) <= (13*k+2*Q)*r*N v.
Proof.
move=> r0 r1 q0 zr base upper.
have [D [dm rule]] := aer_inverse_radial_differential tube tensor dp high field tang dy ux.
have k0 := aer_tube_curvature tube.
have v0 := inner_norm_nonnegative hB v.
have h1 := aer_base_radial_deviation tube tensor dp field tang ux v r0 r1 q0 base upper.
have h2 := le_trans (aer_projection_deviation v)
  (ler_wpM2r v0 (ler_wpM2l (mulr_ge0 (ler0n R 3) k0) zr)).
have vn := le_trans (aer_nearest_lengths tube dp (Z y) ux).1 (ler_wpM2l (ler0n R 2) base).
have h3 := le_trans (aer_shape_derivative_bound tube tensor dp high curv ux dm v (V x))
  (ler_wpM2l (mulr_ge0 (mulr_ge0 (ler0n R 4) k0) v0) vn).
have iden : M x (Y x v-L v) =
    (DZ y (F x v)-F x v)+(F x v-M x (L v))+-D v (V x).
  rewrite -rule (linB (hom_linear (M x))) addrA subrK.
  by rewrite [D v _ + _]addrC [(_ + D v _) - _]addrAC addrK.
rewrite iden; apply: (le_trans (inner_norm_triangle hB _ _)).
rewrite inner_normN.
apply: (le_trans (lerD (le_trans (inner_norm_triangle hB _ _) (lerD h1 h2)) h3)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
(** Source for [aer_half_gradient_derivative]: blueprint in:frequency,
    after eq:in:heightidentity. The factor two bounds the
    operator norm of the inverse. *)
Theorem aer_half_gradient_derivative (r Q : R) :
  0 <= r -> r <= 1 -> 0 <= Q -> N (z x) <= r -> N (Z y) <= r ->
  ON (G0 y-L) <= Q*r^+2 ->
  ON (Y x-L) <= (26*k+4*Q)*r.
Proof.
move=> r0 r1 q0 zr base upper.
have k0 := aer_tube_curvature tube.
have [_ small _] := aer_shape_tube_value tube tensor dp ux.
have [I0 [inv rev]] := aer_shape_inverse small.
have [_ hi _] := aer_shape_inverse_norms small rev.
apply: (@hom_operator_norm_least R E E B B hB hB n _ basis).
- exact: mulr_ge0 (addr_ge0 (mulr_ge0 (ler0n R 26) k0) (mulr_ge0 (ler0n R 4) q0)) r0.
move=> v.
have h := aer_half_gradient_image v r0 r1 q0 zr base upper.
pose w := Y x v-L v.
have le := hom_operator_norm_bound hB hB basis I0 (M x w).
rewrite inv in le.
rewrite (linB (hom_eval_linear _)).
apply: (le_trans le).
apply: (le_trans (ler_pM (hom_operator_norm_nonnegative _ _ _ _)
  (inner_norm_nonnegative hB _) hi h)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End RadialComparison.
