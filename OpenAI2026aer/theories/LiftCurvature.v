(** OpenAI (2026), Lemma 2.2, blueprint lt:new-lift.
    The curvature terms of the divergence. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormOperatorNormUP NormRegularity NormRegularityOperations
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialBilinearProduct
  NormDifferentialLocal NormDifferentialDirectional RelativeClassUP
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities EuclideanHomOperator
  FiniteCoordinates TangentConeUP NormalConeUP EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardHomInnerProduct AllardOrthogonalProjectors.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity.
From OpenAI2026aer Require Import NearestTube TangentTensor OperatorCalculus.
From Federer Require Import EuclideanAdjoint EuclideanAdjointBound EuclideanRelativeExtension
  ProductInnerDifferential NormDifferentialSubtraction.
From OpenAI2026aer Require Import NearestDifferential.

From OpenAI2026aer Require Import TangentRegularity ShapeTrace LiftField.
From MK2 Require Import HeightCurvatureSecondForm HeightProjectorPairings.

From Federer Require Import InnerCauchy NormDifferentialFiniteCalculus
  OrthonormalFamilies.
From KolasinskiMenne2017 Require Import SecondFormNorm.
From MK2 Require Import ShapeOperatorContraction.
From OpenAI2026aer Require Import TensorDerivative Codazzi TensorTrace MeanField RelativeDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LiftCurvature.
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
Variable U : set X.
Variable k : R.
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation ad := (@euclidean_adjoint R n).
Local Notation hb := (inner_bilinear hB).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Variable Xi : E -> J.
Hypothesis tensor : @aer_reference_tensor R n m S Xi.
Local Notation surface := (aer_tube_manifold tube).
Local Notation h := (@aer_mean_field R n Xi).
Local Notation Q y := (tau y).

(** Source for [aer_tangent_of_fixed]: blueprint st:manifold,
    definition of the tangent projector. *)
Lemma aer_tangent_of_fixed y a : S y -> tau y a = a -> Tan y a.
Proof.
move=> sy fixed; rewrite -fixed; exact: (@aer_tangent_range R n m S surface y a sy).
Qed.

(** Source for [aer_tensor_norm]: blueprint st:setting,
    eq:st:curvature. Pass from unit vectors to arbitrary tangent
    vectors using Kolasiński and Menne (2017), 3.1. *)
Lemma aer_tensor_norm y :
  S y -> forall a v, tau y a = a -> tau y v = v ->
    N (Xi y a v) <= k * N a * N v.
Proof.
move=> sy a v fa fv.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have bound := @aer_tube_form R n m S U k tube y sy b form.
have [sym _ _] := @aer_tensor_algebra R n m S surface Xi tensor y sy.
pose T := [set u | tau y u = u].
have zero : T 0 by rewrite /T /= (lin0 (hom_linear (tau y))).
have span r u w : T u -> T w -> T (r*:u+w).
  by rewrite /T /= (linD (hom_linear _)) (linZ (hom_linear _))=> -> ->.
have lin r u w t : T u -> T w -> T t -> Xi y (r*:u+w) t = r*:Xi y u t + Xi y w t.
  by rewrite (linD (hom_linear (Xi y))) (linZ (hom_linear _)).
have unit : (km_3_1_second_form_norm T (fun u w => Xi y u w) <= k%:E)%E.
  apply: ge_ereal_sup=> _ [->|[u [w [tu [tw [nu [nw ->]]]]]]].
  - by rewrite lee_fin; exact: (aer_tube_curvature tube).
  apply: (le_trans _ bound); apply: ereal_sup_ubound; right.
  exists (tau y u),(tau y w).
  have img x := @aer_tangent_range R n m S surface y x sy.
  rewrite (@tensor y sy b form); split; first exact: img.
  split; first exact: img.
  by move: tu tw; rewrite /T /= => -> ->.
rewrite -mulrA.
exact (@km_3_1_second_form_norm_bound R n T (fun u w => Xi y u w) k zero span
  (fun u w _ _ => sym u w) lin unit a v fa fv).
Qed.

(** Source for [aer_tensor_derivative_bound]: blueprint st:setting,
    eq:st:curvature. The differential is tested only on tangent
    directions. Both arguments of its value are ambient vectors. *)
Definition aer_tensor_derivative_bound :=
  forall (W : set E) (G : E -> J) y (L : Hom E J), S y ->
    (forall x, S x -> W x -> Xi x = G x) ->
    has_norm_differential N OJ W G y L ->
    forall v, Tan y v -> forall a w,
      N (L v a w) <= k^+2 * N v * N a * N w.
Variables (W : set E) (G : E -> J) (y : E) (L : Hom E J).
Hypotheses (sy : S y) (agree : forall x, S x -> W x -> Xi x = G x)
  (dg : has_norm_differential N OJ W G y L).

(** Source for [aer_lift_curvature_bound]: blueprint lt:new-lift,
    eq:lt:lift:K. Test the derivative term on a unit vector. *)
Lemma aer_lift_curvature_bound (b z : E) :
  aer_tensor_derivative_bound -> forall a v, N a = 1 -> tau y v = v ->
    `|B (L v b a) z| <= k^+2 * N z * N b * N v.
Proof.
move=> bound a v unit fv.
have h := @bound W G y L sy agree dg v (aer_tangent_of_fixed sy fv) b a.
rewrite unit mulr1 in h.
apply: (le_trans (inner_cauchy hB _ _)).
apply: (le_trans (ler_wpM2r (inner_norm_nonnegative hB z) h)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

Variable D : E -> H.
Hypotheses (mn : (m <= n)%N) (high : @is_euclidean_submanifold R n m 3 S)
  (dh : @aer_tangential_derivative R n m S h D).

(** Source for [aer_lift_curvature_trace]: blueprint lt:new-lift,
    eq:lt:lift:codazzi. Interchange the differentiated argument
    and the first tensor argument after pairing with z. *)
Theorem aer_lift_curvature_trace (b z : E) :
  Tan y b -> Nor y z ->
  forall u : 'I_m -> E, orthonormal_family B u -> tau y = frame_projector hB u ->
    B z (D y b) = \sum_i B (L (u i) b (u i)) z.
Proof.
move=> tb nz u orth frame.
have ch := @aer_mean_field_class R n m S Xi surface tensor 1 high.
have [V [f [vy [cf ext]]]] := @ch y sy.
have [F smooth] := (@norm_class_firstP R E E N N GN GN V f).1 cf.
have df := norm_class_one_differential smooth vy.
have same x (sx : S x) (vx : V x) := (ext x sx vx).2.
have tr := @aer_mean_field_derivative R n m S Xi mn surface tensor W G y L high sy
  agree dg V f (F y) b u same df tb orth frame.
rewrite (@dh V f y (F y) sy same df) hom_compE (height_projector_fixed surface sy tb)
  tr (inner_sumr hB).
apply: eq_bigr=> i _.
have fixed : tau y (u i) = u i.
  rewrite frame frame_projectorE (bigD1 i) //= orth eqxx /= scale1r.
  rewrite big1 ?addr0 // => j ne; by rewrite orth eq_sym (negbTE ne) scale0r.
have ti := aer_tangent_of_fixed sy fixed.
rewrite (inner_symmetric hB).
exact (@aer_codazzi R n m S Xi y high tensor sy W G L agree dg b (u i) (u i) z tb ti ti nz).
Qed.
End LiftCurvature.
