(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The ambient derivative of the radial field on the base. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialDerivative.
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

(** Source for [aer_base_normal_derivative]: blueprint lt:new-lift,
    before eq:lt:lift:mixed, used after eq:in:heightidentity.
    Pair the derivative with its own normal component. *)
Lemma aer_base_normal_derivative (v : E) :
  N (DZ y (F x v)-L (DZ y (F x v))) <= k*N (F x v)*N (Z y).
Proof.
have comp := @norm_differential_compose_on R E E E N N N GN GN GN U setT P Z x
  (F x) (DZ y) (fun _ _ => I) diff (norm_class_one_differential field I).
have hor t (ut : U t) : tau (P t) (Z0 t) = Z0 t.
  have st := aer_tube_range tube ut.
  exact: (height_projector_fixed surface st (@tang _ st)).
pose w := DZ y (F x v).
pose b := w-L w.
have pr := @allard_finite_tangent_projector_rank R n m S 2%N y isT surface sy.
have zero : L b = 0 by rewrite /b (linB (hom_linear L))
  (orthogonal_projector_idempotent pr) subrr.
have pair := @aer_tangent_field_normal_derivative R n m S U k tube Xi tensor x (F x)
  (hom_comp (DZ y) (F x)) ux diff Z0 hor comp v b zero.
rewrite hom_compE in pair.
have same : (N b)^+2 = B (Xi y (F x v) (Z y)) b.
  rewrite inner_norm_sqr -pair.
  rewrite {1}/b (bilBl hb) (orthogonal_projector_symmetric pr) zero (bil0r hb) subr0.
  by [].
have small := inner_cauchy_upper hB (Xi y (F x v) (Z y)) b.
rewrite -same in small.
have b0 := inner_norm_nonnegative hB b.
have g0 := inner_norm_nonnegative hB (Xi y (F x v) (Z y)).
apply: (le_trans _ (aer_tensor_ambient_norm tube tensor _ _ sy)).
change (is_true (N b <= N (Xi y (F x v) (Z y)))).
by nra.
Qed.

(** Source for [aer_base_radial_deviation]: blueprint in:frequency,
    after eq:in:heightidentity. Add the normal component to the
    estimate for the covariant derivative. *)
Lemma aer_base_radial_deviation (r Q : R) (v : E) :
  0 <= r -> r <= 1 -> 0 <= Q -> N (Z y) <= r -> ON (G0 y-L) <= Q*r^+2 ->
  N (DZ y (F x v)-F x v) <= (2*k+2*Q)*r*N v.
Proof.
move=> r0 r1 q0 zr upper.
have fv := @aer_nearest_tangent R n m S U k tube x (F x) diff v.
have fixed := height_projector_fixed surface sy fv.
have first := aer_base_normal_derivative v.
have second := le_trans (hom_operator_norm_bound hB hB basis (G0 y-L) (F x v))
  (ler_wpM2r (inner_norm_nonnegative hB _) upper).
rewrite (linB (hom_eval_linear _)) /aer_horizontal_test !hom_compE fixed in second.
have [near _] := aer_nearest_lengths tube dp v ux.
have k0 := aer_tube_curvature tube.
have a := ler_pM (mulr_ge0 k0 (inner_norm_nonnegative hB _)) (inner_norm_nonnegative hB _)
  (ler_wpM2l k0 near) zr.
have rr : r^+2 <= r by nra.
have b := ler_pM (mulr_ge0 q0 (sqr_ge0 r)) (inner_norm_nonnegative hB _)
  (ler_wpM2l q0 rr) near.
have tri := inner_norm_triangle hB (DZ y (F x v)-L (DZ y (F x v))) (L (DZ y (F x v))-F x v).
rewrite addrA subrK in tri.
apply: (le_trans tri (le_trans (lerD (le_trans first a) (le_trans second b)) _)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End RadialDerivative.
