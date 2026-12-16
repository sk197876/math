(** OpenAI (2026), Lemma 2.2, blueprint lt:new-lift.
    The lifted field and its differential on the open tube. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LiftField.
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

(** Source for [aer_lift]: blueprint lt:new-lift, eq:lt:lift:scalar.
    The adjoint applied to the displacement gives the shape
    operator applied to the given field. *)
Definition aer_lift (q : E) := f (p q) - ad (Xi (p q) (f (p q))) (q-p q).

(** Source for [aer_lift_pairing]: blueprint lt:new-lift,
    eq:lt:lift:scalar. *)
Lemma aer_lift_pairing q w :
  B (aer_lift q) w = B (f (p q)) w - B (Xi (p q) (f (p q)) w) (q-p q).
Proof.
by rewrite /aer_lift (bilBl hb) (inner_symmetric hB (ad _ _)) euclidean_adjoint_pairing.
Qed.

(** Source for [aer_adjoint_evaluation]: blueprint lt:new-lift,
    after eq:lt:lift:scalar. The bilinear map has bound one
    by Federer (1969), 1.7.4–6, pp. 30–33. *)
Lemma aer_adjoint_evaluation :
  norm_bounded_bilinear ON N N (fun L v => ad L v).
Proof.
split.
- split.
  + move=> v c L M; by rewrite (@euclidean_adjoint_linear R n c L M).
  by move=> L c v w; exact: linearP.
exists 1; split; first exact: ler01.
move=> L v; rewrite mul1r.
have op := aer_endomorphism_norm L.
exact: (@euclidean_adjoint_same_bound R n L (ON L)
  (norm_operator_nonnegative op) (norm_operator_bound op) v).
Qed.

(** Source for [aer_tensor_extension_near_surface]: blueprint
    lt:new-projection-field, item:lt:pf:class. Choose one ambient
    representative on a neighbourhood by Federer (1969), 3.1.22,
    p. 236. *)
Theorem aer_tensor_extension_near_surface :
  @is_euclidean_submanifold R n m 3 S -> @aer_reference_tensor R n m S Xi ->
  exists (W : set E) (G : E -> J), [ /\ S `<=` W, norm_class GN GJ W G 1%N &
    forall x, S x -> Xi x = G x ].
Proof.
move=> high tensor.
have rel := @aer_tensor_class R n m S (aer_tube_manifold tube) Xi tensor 1 high.
have [W [G [cg [sw agree]]]] :=
  (@euclidean_relative_class_extension R n J OJ GJ S S Xi 1).1 rel.
by exists W,G; split=> // x sx; exact: (agree x sx).2.
Qed.

(** Source for [aer_lift_class]: blueprint lt:new-lift,
    after eq:lt:lift:scalar. *)
Theorem aer_lift_class :
  @is_euclidean_submanifold R n m 3 S -> @aer_reference_tensor R n m S Xi ->
  norm_class GN GN setT f 1%N -> norm_class GN GN U aer_lift 1%N.
Proof.
move=> high tensor cf.
have [W [G [sw cg agree]]] := aer_tensor_extension_near_surface high tensor.
have [cp cz] := aer_nearest_class_one tube.
have cx := @norm_class_compose_on R E E E N N N GN GN GN U setT p f 1 (fun _ _ => I) cp cf.
have ct : norm_class GN GJ U (fun q => Xi (p q)) 1%N.
  have into x (ux : U x) := sw _ (aer_tube_range tube ux).
  have ext := @norm_class_compose_on R E E J N N OJ GN GN GJ U W p G 1 into cp cg.
  apply: (norm_class_domain_agreement _ ext)=> q uq.
  exact: esym (agree _ (aer_tube_range tube uq)).
have c := @aer_class_apply R E H N ON GN GO OJ GJ
  (@mk2_height_second_operator_normP R n) E N GN U _ _ _ ct cx.
exact (norm_class_subtract cx (@norm_class_bilinear R E H E E N ON N N GN GO GN GN
  U _ _ _ 1 aer_adjoint_evaluation c cz)).
Qed.
Variables (W : set E) (G : E -> J) (q : E) (P F Y : H) (L : Hom E J).
Local Notation y := (p q).
Local Notation z := (q-p q).
Local Notation X0 := (f y).
Hypotheses (sw : S `<=` W) (agree : forall x, S x -> Xi x = G x)
  (dp : has_norm_differential N N U p q P)
  (df : has_norm_differential N N setT f y F)
  (dg : has_norm_differential N OJ W G y L)
  (dy : has_norm_differential N N U aer_lift q Y).

(** Source for [aer_lift_differential]: blueprint lt:new-lift,
    the displayed differentiation of eq:lt:lift:scalar. Use the
    product rule twice, first for the tensor and then for the
    adjoint applied to the displacement. *)
Theorem aer_lift_differential (c w : E) :
  B (Y c) w = B (F (P c)) w - B (L (P c) X0 w) z
    - B (Xi y (F (P c)) w) z - B (Xi y X0 w) (c-P c).
Proof.
have into x (ux : U x) := @sw _ (aer_tube_range tube ux).
have ext := @norm_differential_compose_on R E E J N N OJ GN GN GJ U W p G q P L into dp dg.
have dt := @norm_differential_domain_agreement R E J N OJ GN U
  (fun t => G (p t)) (fun t => Xi (p t)) q (hom_comp L P)
  (fun t ut => esym (@agree _ (aer_tube_range tube ut))) ext.
have dx := @norm_differential_compose_on R E E E N N N GN GN GN U setT p f q P F
  (fun _ _ => I) dp df.
have dz := @mk2_height_displacement_differential R n (closure S) U q P dp.
have [D [dd ed]] := @aer_apply_differential R E H N ON GN GO OJ GJ
  (@mk2_height_second_operator_normP R n) E N GN U _ _ _ _ _ dt dx.
have [bil [C [c0 high]]] := aer_adjoint_evaluation.
have dk := @norm_differential_bilinear_product R E H E E N ON N N GN GO GN GN
  (fun T v => ad T v) bil C U (fun t => Xi (p t) (f (p t))) (fun t => t-p t)
  q D _ c0 high dd dz.
have eqn := norm_differential_unique GN GN dy (norm_differential_subtract GN GN dx dk).
have eval : Y c = F (P c) - (ad (D c) z + ad (Xi y X0) (c-P c)).
  by rewrite eqn.
rewrite eval (bilBl hb) (bilDl hb) (inner_symmetric hB (ad _ _))
  (inner_symmetric hB (ad _ (c-P c))) !euclidean_adjoint_pairing.
rewrite ed !hom_compE (linD (hom_eval_linear _)) (bilDl hb).
by rewrite !opprD !addrA.
Qed.
End LiftField.
