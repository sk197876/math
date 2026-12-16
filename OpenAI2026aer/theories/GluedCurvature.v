(** OpenAI (2026), Proposition 7.3. A common curvature bound on all sufficiently small patches *)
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

From OpenAI2026aer Require Import LiftCurvature.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedCurvature.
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

Variable Xi : E -> J.
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (high : @is_euclidean_submanifold R n m 3 S)
  (tensor : @aer_reference_tensor R n m S Xi).
Local Notation sf := (@mk2_second_fundamental_form_norm R n).
Local Notation form T := (@is_local_second_fundamental_form R n T).
Local Notation bound T k := ((fun A0 : set E => forall y, A0 y -> forall b,
  form A0 y b -> (sf (norm_tangent_cone N A0 y) b <= k%:E)%E) T).


(** Source for [aer_glued_tensor_norm]: blueprint st:setting,
    eq:st:curvature. The second operator norm bounds evaluation
    at two ambient vectors. *)
Lemma aer_glued_tensor_norm (P : J) (u v : E) :
  N (P u v) <= OJ P * N u * N v.
Proof.
exact (le_trans (norm_operator_bound (aer_endomorphism_norm _) _)
  (ler_wpM2r (inner_norm_nonnegative hB _)
    (norm_operator_bound (@mk2_height_second_operator_normP R n P) u))).
Qed.

(** Source for [aer_glued_form_bound]: blueprint st:setting,
    eq:st:curvature. Take the supremum over tangent vectors of
    unit length in the definition of the norm of the second
    fundamental form. *)
Lemma aer_glued_form_bound k :
  0 <= k -> (forall y, S y -> OJ (Xi y) <= k) -> bound S k.
Proof.
move=> kn cap y sy b form0.
apply: ge_ereal_sup=> _ [->|[u [v [tu [tv [nu [nv ->]]]]]]]; first by rewrite lee_fin.
have le := aer_glued_tensor_norm (Xi y) u v.
rewrite (@tensor _ sy b form0) (height_projector_fixed surface sy tu)
  (height_projector_fixed surface sy tv) nu nv !mulr1 in le.
by rewrite lee_fin; exact (le_trans le (cap _ sy)).
Qed.

End GluedCurvature.

Section GluedCurvatureBound.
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

Variable Xi : E -> J.
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S)
  (high : @is_euclidean_submanifold R n m 3 S)
  (tensor : @aer_reference_tensor R n m S Xi).
Local Notation sf := (@mk2_second_fundamental_form_norm R n).
Local Notation form T := (@is_local_second_fundamental_form R n T).
Local Notation bound T k := ((fun A0 : set E => forall y, A0 y -> forall b,
  form A0 y b -> (sf (norm_tangent_cone N A0 y) b <= k%:E)%E) T).

Variable b : E.
Hypothesis sb : S b.

(** Source for [aer_glued_tensor_neighbourhood]: blueprint ce:center,
    eq:ce:geometry. Work with a single extension of the tensor
    around the centre and bound its first differential. *)
Lemma aer_glued_tensor_neighbourhood :
  exists d k (W : set E) (G : E -> J) (D : E -> Hom E J),
    [ /\ 0 < d, 1 <= k, (forall x, S x -> W x -> Xi x = G x) &
      forall y, N (y-b) < d ->
      [ /\ W y, OJ (G y) <= k, has_norm_differential N OJ W G y (D y) &
      forall v, OJ (D y v) <= k^+2*N v ] ].
Proof.
have [W [G [wb [cg agree]]]] := @aer_tensor_class R n m S surface Xi tensor 1 high b sb.
have [D smooth] := (@norm_class_firstP R E J N OJ GN GJ W G).1 cg.
have [M [mn upper]] := norm_differential_bounded (norm_class_one_differential smooth wb).
have [[a [ap inside]] cont] := norm_class_one_zero smooth wb.
have [c [cp near]] := cont _ ltr01.
have [e [ep next]] := norm_class_one_continuity smooth wb ltr01.
pose d := Num.min a (Num.min c e).
pose k := 1 + OJ (G b) + M.
have nn := real_seminorm_nonnegative GJ.1 (G b).
have kp : 1 <= k by rewrite /k; lra.
have dp : 0 < d by rewrite /d !lt_min ap cp ep.
exists d,k,W,G,D; split=> //.
- by move=> x sx wx; exact (agree x sx wx).2.
move=> y; rewrite /d !lt_min=> /andP[ya /andP[yc ye]].
have wy := inside _ ya.
have le := near _ wy yc.
have dv := next _ wy ye.
rewrite addrC subrK in wy le dv.
split=> //.
- have est := real_seminorm_triangle GJ.1 (G y-G b) (G b).
  rewrite subrK in est; rewrite /k; lra.
- exact (norm_class_one_differential smooth wy).
move=> v.
have le0 := dv v; rewrite (linB (hom_eval_linear _)) mul1r in le0.
have est := real_seminorm_triangle GJ.1 (D y v-D b v) (D b v).
rewrite subrK in est.
apply: (le_trans est); apply: (le_trans (lerD le0 (upper v))).
rewrite -{1}[N v]mul1r -mulrDl.
apply: ler_wpM2r; first exact (inner_norm_nonnegative hB _).
have kk : k <= k^+2 by rewrite expr2; nra.
by apply: (le_trans _ kk); rewrite /k; lra.
Qed.

(** Source for [aer_glued_curvature_bound]: blueprint ce:center,
    eq:ce:geometry, and st:setting. On the patch all differentials
    of extensions agree on the tangent cone by Federer (1969),
    3.1.22. The constants are independent of the patch. *)
Theorem aer_glued_curvature_bound :
  exists d k, [ /\ 0 < d, 1 <= k &
    forall T : set X, T `<=` S -> (forall y, T y -> N (y-b) < d) ->
    @is_euclidean_submanifold R n m 2 T ->
    @aer_reference_tensor R n m T Xi ->
    bound T k /\ @aer_tensor_derivative_bound R n T k Xi ].
Proof.
have [d [k [W [G [D [dp kp agree near]]]]]] := aer_glued_tensor_neighbourhood.
exists d,k; split=> // T ts small regular rest.
split.
- apply: (@aer_glued_form_bound R n m T Xi regular rest k (le_trans ler01 kp)).
  move=> y ty; have [wy le _ _] := near _ (small _ ty).
  by rewrite (agree _ (ts _ ty) wy).
move=> A F y L ty same diff u tu v w.
have [wy _ dg cap] := near _ (small _ ty).
have eqn := @aer_relative_derivatives_agree R n T J OJ GJ Xi A W F G y L (D y)
  ty same (fun x tx wx => agree _ (ts _ tx) wx) diff dg u tu.
rewrite eqn.
exact (le_trans (aer_glued_tensor_norm (D y u) v w)
  (ler_wpM2r (inner_norm_nonnegative hB _) (ler_wpM2r (inner_norm_nonnegative hB _) (cap u)))).
Qed.
End GluedCurvatureBound.
