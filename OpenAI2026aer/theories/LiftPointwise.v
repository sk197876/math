(** OpenAI (2026), Lemma 2.2, blueprint lt:new-lift.
    The pointwise divergence estimate for the actual lift. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.
From OpenAI2026aer Require Import NearestTube NearestDifferential TangentTensor
  OperatorCalculus TangentRegularity ShapeTrace LiftField LiftNormal
  TensorDerivative MeanField RelativeDerivative LiftCurvature TiltBlock
  ShapeInverse LiftBlocks LiftEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LiftPointwise.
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
Local Notation hb := (inner_bilinear hB).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Variables (Xi : E -> J) (f : E -> E).
Hypothesis tensor : @aer_reference_tensor R n m S Xi.
Local Notation surface := (aer_tube_manifold tube).
Local Notation lift := (@aer_lift R n S Xi f).
Variable D : E -> H.
Hypotheses (mn : (m <= n)%N) (high : @is_euclidean_submanifold R n m 3 S)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (curv : @aer_tensor_derivative_bound R n S k Xi)
  (tang : forall x, S x -> Tan x (f x)).
Variables (q : E) (F Y : H).
Local Notation y := (p q).
Local Notation z := (q-p q).
Local Notation X0 := (f y).
Hypotheses (uq : U q) (df : has_norm_differential N N setT f y F)
  (dy : has_norm_differential N N U lift q Y).
Local Notation sy := (aer_tube_range tube uq).
Local Notation plane := (@aer_tangent_plane R n m S y surface sy).
Local Notation IP := (hom_inner hB hB basis).
Local Notation G0 := (aer_tangent_block plane F).
Variable T : projection_grassmann R n m.
Local Notation e := (aer_tilt plane T).
Local Notation tilt := (aer_tilt_operator plane T).

(** Source for [aer_lift_pointwise]: blueprint lt:new-lift,
    eq:lt:lift:main. The set need only be of class three. *)
Theorem aer_lift_pointwise :
  `|IP Y (set_val T) - IP F (tau y) + IP tilt G0 + B z (D y X0)| <=
    4*k*N z*e*ON G0 +
    (2 * m%:R*k^+3*(N z)^+2 + 6*Num.sqrt (m%:R : R)*k^+2*Num.sqrt e*N z)*N X0.
Proof.
have [W [G [sw cg agree]]] := aer_tensor_extension_near_surface tube high tensor.
have [dG field] := (@norm_class_firstP R E J N OJ GN GJ W G).1 cg.
have dg := norm_class_one_differential field (sw _ sy).
pose L := dG y.
pose Q := fun v a => B (L v X0 a) z.
have ext x (sx : S x) (_ : W x) := agree x sx.
have [dP smooth] := (@norm_class_firstP R E E N N GN GN U p).1 (aer_nearest_class_one tube).1.
have dp := norm_class_one_differential smooth uq.
pose P := dP q.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S _ surface sy.
have [A [R0 [toS fixed sym pair [norm small inv inv' formula]]]] :=
  @aer_nearest_differential R n m S U k tube q uq P dp b form.
have shape v w : B (A v) w = B (Xi y v w) z by rewrite (@tensor y sy b form) pair.
have [/andP [_ ck] _] := @aer_tube_form_norm R n m S U k tube q uq b form.
have r0 := inner_norm_nonnegative hB z.
have k0 := aer_tube_curvature tube.
have major := le_trans norm (ler_wpM2r r0 ck).
have [_ commute _] := @aer_shape_inverse_structure R n m plane A toS fixed sym R0 inv inv'.
have normal v (nv : tau y v = 0) : tau y (Y v) = Y v /\
    forall a, B a (Y v) = - B (Xi y a X0) v.
  have pv : P v = 0 by rewrite formula hom_compE nv (lin0 (hom_linear R0)).
  exact (@aer_lift_normal_response R n m S U k tube Xi f tensor q P Y uq dp W G F L
    sw agree df dg dy v pv).
have tx := @tang y sy.
have fx := height_projector_fixed surface sy tx.
have mixed := @aer_mixed_cancellation R n m plane A R0 Y k (N z) X0 k0 small major inv'
  commute (Xi y) fx (toS X0) (@aer_tensor_norm R n m S U k tube Xi tensor y sy).
have response a v (fa : tau y a = a) (nv : tau y v = 0) :
    B (Y a) v = B (Xi y (R0 a) (X0-A X0)) v.
  have h := @aer_lift_tangent_response R n m S U k tube Xi f tensor q P Y uq dp dy
    A shape tang a v nv.
  by rewrite formula hom_compE fa in h.
have mix := mixed response (fun a v _ nv => (normal v nv).2 a).
have diag := @aer_lift_diagonal R n m S U k tube Xi f tensor q P Y uq dp W G F L
  sw agree df dg dy A shape R0 fixed formula.
have same a : G0 (tau y a) = G0 a.
  by rewrite /aer_tangent_block !hom_compE !aer_tangent_planeE
    (height_projector_fixed surface sy (@aer_tangent_range R n m S surface y a sy)).
rewrite -[IP F (tau y)](@aer_tangent_block_trace R n m plane F).
apply: (@aer_lift_estimate R n m plane T A R0 Y k (N z) X0 k0 r0 small major
  inv inv' commute G0 Q (B z (D y X0)) same (fun v nv => (normal v nv).1) mix diag).
- move=> a v _ unit fv.
  exact (@aer_lift_curvature_bound R n m S U k tube Xi W G y L sy ext dg X0 z curv a v unit fv).
- move=> v a; by rewrite /Q (linB (hom_linear L)) (linB (hom_eval_linear X0))
    (linB (hom_eval_linear a)) (bilBl hb).
exact (@aer_lift_curvature_trace R n m S U k tube Xi tensor W G y L sy ext dg D
  mn high dh X0 z tx (aer_tube_normal tube uq)).
Qed.
End LiftPointwise.
