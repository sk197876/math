(** OpenAI (2026), Lemma 2.2, blueprint lt:new-lift.
    The normal component of the derivative of a tangential field. *)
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
From Federer Require Import AdjointLaws EuclideanAdjoint EuclideanAdjointBound EuclideanRelativeExtension
  ProductInnerDifferential NormDifferentialSubtraction.
From OpenAI2026aer Require Import NearestDifferential.

From OpenAI2026aer Require Import TangentRegularity ShapeTrace LiftField.
From MK2 Require Import HeightCurvatureSecondForm HeightProjectorPairings.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LiftNormal.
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
Variables (Xi : E -> J) (f : E -> E).
Hypothesis tensor : @aer_reference_tensor R n m S Xi.
Local Notation surface := (aer_tube_manifold tube).
Local Notation lift := (@aer_lift R n S Xi f).

(** Source for [aer_tensor_projected]: blueprint lt:new-projection-field,
    item:lt:pf:b. *)
Lemma aer_tensor_projected y :
  S y -> forall a w, Xi y a (tau y w) = Xi y a w.
Proof.
move=> sy a w.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have range := @aer_tangent_range R n m S surface y w sy.
by rewrite !(@tensor y sy b form) (height_projector_fixed surface sy range).
Qed.

(** Source for [aer_lift_tangent]: blueprint lt:new-lift,
    eq:lt:lift:scalar and lt:new-projection-field, item:lt:pf:A. *)
Lemma aer_lift_tangent :
  (forall x, S x -> Tan x (f x)) ->
  forall q, U q -> tau (p q) (lift q) = lift q.
Proof.
move=> tang q uq.
have sy := aer_tube_range tube uq.
have sym := @mk2_4_2_tangent_projector_self_adjoint R n m S _ surface sy.
have ft := height_projector_fixed surface sy (@tang _ sy).
apply: (inner_vectors_ext hB)=> v.
rewrite (inner_symmetric hB v) sym (inner_symmetric hB v) !aer_lift_pairing.
by rewrite -sym ft (aer_tensor_projected sy).
Qed.

Variables (q : E) (P Y : H).
Local Notation y := (p q).
Hypotheses (uq : U q) (dp : has_norm_differential N N U p q P).
Local Notation sy := (aer_tube_range tube uq).

(** Source for [aer_tangent_field_normal_derivative]: blueprint
    lt:new-lift, calculation before eq:lt:lift:mixed. Differentiate
    the tangency identity along the nearest point projection. *)
Theorem aer_tangent_field_normal_derivative (g : E -> E) :
  (forall x, U x -> tau (p x) (g x) = g x) ->
  has_norm_differential N N U g q Y ->
  forall a v, tau y v = 0 -> B (Y a) v = B (Xi y (P a) (g q)) v.
Proof.
move=> tang dy a v nv.
have rel := @aer_tangent_projector_class R n m 0 S surface.
have [W [G [cg [sw agree]]]] :=
  (@euclidean_relative_class_extension R n H ON GO S S tau 1).1 rel.
have [D smooth] := (@norm_class_firstP R E H N ON GN GO W G).1 cg.
have dg := norm_class_one_differential smooth (sw _ sy).
have into x (ux : U x) := sw _ (aer_tube_range tube ux).
have dt := @norm_differential_compose_on R E E H N N ON GN GN GO U W p G q P _
  into dp dg.
have [A [da eval]] := @aer_apply_differential R E E N N GN GN ON GO
  (@aer_endomorphism_norm R n) E N GN U _ _ _ _ _ dt dy.
have iden x (ux : U x) : G (p x) (g x) = g x.
  by rewrite -(agree _ (aer_tube_range tube ux)).2 tang.
have same := @norm_differential_domain_agreement R E E N N GN U _ g q A iden da.
have ea := eval a.
rewrite (norm_differential_unique GN GN same dy) hom_compE -(agree _ sy).2 in ea.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have pair := @aer_tensor_extension_value R n m S surface W G y (D y) b sy
  (fun x sx _ => esym (agree x sx).2) dg form (P a) (g q).
have pa := @aer_nearest_tangent R n m S U k tube q P dp a.
rewrite -(@tensor _ sy b form) aer_tensor_extensionE
  (height_projector_fixed surface sy pa) (tang _ uq) in pair.
rewrite ea (bilDl hb) pair (@mk2_4_2_tangent_projector_self_adjoint R n m S _ surface sy).
by rewrite nv (bil0r hb) addr0.
Qed.
Variables (W : set E) (G : E -> J) (F : H) (L : Hom E J).
Hypotheses (sw : S `<=` W) (agree : forall x, S x -> Xi x = G x)
  (df : has_norm_differential N N setT f y F)
  (dg : has_norm_differential N OJ W G y L)
  (dy : has_norm_differential N N U lift q Y).
Local Notation rule := (@aer_lift_differential R n m S U k tube Xi f W G q P F Y L
  sw agree dp df dg dy).
Local Notation X0 := (f y).
Local Notation z := (q-p q).

(** Source for [aer_lift_normal_response]: blueprint lt:new-lift,
    eq:lt:lift:normal. On the kernel of the nearest point
    differential only the displacement varies. *)
Lemma aer_lift_normal_response v :
  P v = 0 ->
  tau y (Y v) = Y v /\ forall a, B a (Y v) = - B (Xi y a X0) v.
Proof.
move=> zero.
have val a : B a (Y v) = - B (Xi y X0 a) v.
  rewrite (inner_symmetric hB) rule zero (lin0 (hom_linear F))
    (lin0 (hom_linear L)) !hom_zeroE (lin0 (hom_linear (Xi y))) hom_zeroE.
  by rewrite !(bil0l hb) !subr0 sub0r.
have [sym _ _] := @aer_tensor_algebra R n m S surface Xi tensor y sy.
split.
- apply: (inner_vectors_ext hB)=> a.
  by rewrite -(@mk2_4_2_tangent_projector_self_adjoint R n m S _ surface sy)
    !val (aer_tensor_projected sy).
by move=> a; rewrite val sym.
Qed.

Variable A : H.
Hypothesis shape : forall a w, B (A a) w = B (Xi y a w) z.

(** Source for [aer_lift_value]: blueprint lt:new-lift,
    eq:lt:lift:scalar. *)
Lemma aer_lift_value : lift q = X0 - A X0.
Proof.
apply: (inner_vectors_ext hB)=> w.
by rewrite (inner_symmetric hB w) (inner_symmetric hB w) aer_lift_pairing (bilBl hb) shape.
Qed.

(** Source for [aer_lift_tangent_response]: blueprint lt:new-lift,
    eq:lt:lift:tangent. Evaluate the normal component by applying
    the tangency identity to the lifted field itself. *)
Lemma aer_lift_tangent_response :
  (forall x, S x -> Tan x (f x)) ->
  forall a v, tau y v = 0 -> B (Y a) v = B (Xi y (P a) (X0-A X0)) v.
Proof.
move=> tang a v nv; rewrite -aer_lift_value.
exact (@aer_tangent_field_normal_derivative lift (aer_lift_tangent tang) dy a v nv).
Qed.
(** Source for [aer_tensor_normal_pairing]: blueprint lt:new-projection-field,
    item:lt:pf:b. *)
Lemma aer_tensor_normal_pairing a v w :
  tau y w = w -> B (Xi y a v) w = 0.
Proof.
move=> fw.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have [_ _ normal _] := form.
have range u := @aer_tangent_range R n m S surface y u sy.
rewrite (@tensor _ sy b form) -[w]fw.
rewrite (inner_symmetric hB); exact: normal (range a) (range v) (range w).
Qed.

(** Source for [aer_lift_diagonal]: blueprint lt:new-lift,
    eq:lt:lift:hh, tested on a tangent vector. *)
Lemma aer_lift_diagonal (R0 : H) :
  (forall v, A (tau y v) = A v) -> P = hom_comp R0 (tau y) ->
  forall a, tau y a = a ->
  B (Y a) a = B ((hom_comp (hom_of_linear (linear_id E)-A)
      (hom_comp (hom_comp (tau y) (hom_comp F (tau y))) R0)) a) a
    - B (L (R0 a) X0 a) z.
Proof.
move=> fixed formula a fa.
have pa : P a = R0 a by rewrite formula hom_compE fa.
have tp := height_projector_fixed surface sy (@aer_nearest_tangent R n m S U k tube q P dp a).
have zero : B (Xi y X0 a) (a-P a) = 0.
  by rewrite (bilBr hb) (aer_tensor_normal_pairing _ _ fa)
    (aer_tensor_normal_pairing _ _ tp) subrr.
rewrite rule zero subr0 -shape addrAC !hom_compE -pa tp.
rewrite (linB (hom_eval_linear _)) hom_of_linearE (bilBl hb) fixed.
by rewrite (@mk2_4_2_tangent_projector_self_adjoint R n m S _ surface sy) fa.
Qed.
End LiftNormal.
