(** OpenAI (2026), §2, blueprint lt:new-projection-field.
    Extend the second fundamental form by precomposing both
    arguments with the tangent projection. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneNormalization NormOperatorNormUP ContinuousOperatorUP
  NormRegularity NormRegularityDerivativeField NormRegularityLinearMaps NormRegularityBilinear
  NormBoundedBilinearUP ContinuousMultilinearUP ContinuousMultilinearSealed
  ContinuousMultilinearOne ContinuousMultilinearNorm
  NormSecondDifferenceUP NormSecondDifferenceEstimate NormSecondDifferenceSymmetry
  NormDifferentialBilinearProduct.

From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities EuclideanHomOperator FiniteCoordinates TangentConeUP
  NormalConeUP NormFiniteLinearBound PartialFunctionUP NormClassOneUP NormRegularityFiniteSum
  NormRegularityOperations EuclideanSubmanifoldUP CriticalManifoldClassLaws
  CriticalRelativeDifferentialLaws RelativeClassUP HomSpaceTopology.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteMeanCurvature
  AllardFiniteTangentProjector.
From KolasinskiMenne2017 Require Import ProjectionDerivativePairing SecondFundamentalFormProjector SecondFormNorm.
From MK2 Require Import HeightNearestSecondOperator HeightCurvatureSecondForm
  HeightProjectorPairings HeightCurvatureBound.
From OpenAI2026aer Require Import TangentRegularity OperatorCalculus.
From Federer Require Import GrassmannSubspaces GrassmannHomogeneousSpace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentTensor.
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
Variable S : set E.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation Nor y := (inner_normal_cone N B S y).
Local Notation isForm y b := (@is_local_second_fundamental_form R n S y b).
(** Source for [aer_endomorphism_norm]: Federer (1969), 1.7.6,
    p. 33. Use the same norm on both copies of the Euclidean space. *)
Lemma aer_endomorphism_norm (L : H) : is_norm_operator_norm N N L (ON L).
Proof.
exact (continuous_operator_norm_laws (@euclidean_hom_operator_space R n n) L).
Qed.

(** Source for [aer_tensor_extension]: blueprint st:manifold,
    eq:st:Xi, and lt:new-projection-field, eq:lt:pf:tangent.
    P is the local extension of the tangent projector and D its
    differential. *)
Definition aer_tensor_extension (P : H) (D : J) : J :=
  swap (hom_comp (swap (hom_comp D P)) P).

(** Source for [aer_tensor_extensionE]: blueprint lt:new-projection-field,
    item:lt:pf:b. *)
Lemma aer_tensor_extensionE (P : H) (D : J) v w :
  aer_tensor_extension P D v w = D (P v) (P w).
Proof.
by rewrite /aer_tensor_extension mk2_height_swap_linearE hom_compE
  mk2_height_swap_linearE hom_compE.
Qed.

(** Source for [aer_tensor_extension_class]: blueprint
    lt:new-projection-field, item:lt:pf:class. Precomposition in
    either variable is a bounded bilinear operation. *)
Lemma aer_tensor_extension_class (W : set E) (P : E -> H) (D : E -> J) j :
  norm_class GN GO W P j -> norm_class GN GJ W D j ->
  norm_class GN GJ W (fun y => aer_tensor_extension (P y) (D y)) j.
Proof.
move=> cp cd.
have step (Q : E -> J) : norm_class GN GJ W Q j ->
    norm_class GN GJ W (fun y => swap (hom_comp (Q y) (P y))) j.
  move=> cq.
  have cc := @norm_class_bilinear R E J H J N OJ ON OJ GN GJ GO GJ W Q P
    (@hom_comp R E E H) j (@mk2_height_compose_operator_bound R n) cq cp.
  exact (@norm_class_postcompose_linear R E J J N OJ OJ GN GJ GJ W _ swap j
    (@mk2_height_swap_linear_bound R n) cc).
exact: (step _ (step _ cd)).
Qed.

(** Source for [aer_reference_tensor]: blueprint st:manifold.
    The values on arbitrary vectors agree for all representatives
    of the second fundamental form. *)
Definition aer_reference_tensor (Xi : E -> J) :=
  forall y, S y -> forall b, isForm y b ->
    forall v w, Xi y v w = b (tau y v) (tau y w).

Hypothesis surface : @is_euclidean_submanifold R n m 2 S.

(** Source for [aer_tangent_range]: blueprint st:manifold.
    The tangent projector takes values in the tangent cone. *)
Lemma aer_tangent_range y v : S y -> Tan y (tau y v).
Proof.
move=> sy.
have [_ [W [eqn [inside _]]]] :=
  @allard_finite_tangent_projector_specification R n m S 2%N y isT surface sy.
by rewrite eqn; exact: inside.
Qed.

(** Source for [aer_tensor_extension_value]: blueprint
    lt:new-projection-field, eq:lt:pf:tangent. Use the derivative
    pairing of Kolasiński and Menne (2017), 3.1. *)
Lemma aer_tensor_extension_value (W : set E) (P : E -> H) y (D : J) b :
  S y -> (forall x, S x -> W x -> P x = tau x) ->
  has_norm_differential N ON W P y D -> isForm y b ->
  forall u v, aer_tensor_extension (tau y) D u v = b (tau y u) (tau y v).
Proof.
move=> sy agree dp form u v.
have [value _] := @km_3_1_projector_differential_pairings R n m S W P y D b
  surface sy agree dp form.
have [sym _ _ _] := form.
have tu := @aer_tangent_range y u sy; have tv := @aer_tangent_range y v sy.
by rewrite aer_tensor_extensionE (sym _ _ tu tv) (value _ _ tv tu).
Qed.
(** Source for [aer_reference_tensor_exists]: blueprint st:manifold,
    eq:st:Xi. Local tangent projectors supply the ambient bilinear
    map. No choice of its values off S enters the formula. *)
Theorem aer_reference_tensor_exists : exists Xi, aer_reference_tensor Xi.
Proof.
have each y : exists L : J, S y -> forall b, isForm y b ->
    forall u v, L u v = b (tau y u) (tau y v).
  case: (pselect (S y))=> sy; last by exists 0=> h; exfalso; exact: sy h.
  have [W [P [wy [cp agree]]]] := @aer_tangent_projector_class R n m 0 S surface y sy.
  have [D [_ diff]] := @aer_derivative_field R E H N ON GN GO OJ GJ
    (@mk2_height_second_operator_normP R n) W P 0 cp.
  exists (aer_tensor_extension (tau y) (D y))=> _ b form.
  exact (@aer_tensor_extension_value W P y (D y) b sy
    (fun z sz wz => esym (agree z sz wz).2) (diff _ wy) form).
by have [Xi value] := choice each; exists Xi.
Qed.

Variable Xi : E -> J.
Hypothesis tensor : aer_reference_tensor Xi.

(** Source for [aer_tensor_class]: blueprint lt:new-projection-field,
    item:lt:pf:class. For a submanifold of class j+2 the extended
    second fundamental form is of class j relative to S. *)
Theorem aer_tensor_class j :
  @is_euclidean_submanifold R n m j.+2 S ->
  @norm_class_relative R E J N OJ GN GJ S S Xi j.
Proof.
move=> high y sy.
have [W [P [wy [cp agree]]]] := @aer_tangent_projector_class R n m j S high y sy.
have [D [cd diff]] := @aer_derivative_field R E H N ON GN GO OJ GJ
  (@mk2_height_second_operator_normP R n) W P j cp.
exists W,(fun x => aer_tensor_extension (P x) (D x)); split=> //; split.
- exact: (aer_tensor_extension_class (norm_class_lower (leqnSn j) cp) cd).
move=> x sx wx; split=> //.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S x surface sx.
apply: hom_ext=> u; apply: hom_ext=> v.
rewrite (@tensor x sx b form) -(agree x sx wx).2.
exact: esym (@aer_tensor_extension_value W P x (D x) b sx
  (fun z sz wz => esym (agree z sz wz).2) (diff x wx) form u v).
Qed.

(** Source for [aer_tensor_algebra]: blueprint lt:new-projection-field,
    item:lt:pf:b and item:lt:pf:h. The tensor is symmetric in
    the two arguments and vanishes on the normal space. *)
Lemma aer_tensor_algebra y : S y ->
  [ /\ forall u v, Xi y u v = Xi y v u,
    forall u v, Xi y (tau y u) (tau y v) = Xi y u v &
    forall u v, tau y v = 0 -> Xi y u v = 0 ].
Proof.
move=> sy.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S y surface sy.
have eqn := @tensor y sy b form.
have [sym _ _ _] := form.
have fixed u := @height_projector_fixed R n m S y (tau y u) surface sy
  (@aer_tangent_range y u sy).
split.
- move=> u v; rewrite !eqn; exact: sym (aer_tangent_range _ sy) (aer_tangent_range _ sy).
- by move=> u v; rewrite !eqn !fixed.
move=> u v hv.
have h : Xi y u v = Xi y u 0 by rewrite !eqn hv (lin0 (hom_linear (tau y))).
by rewrite h (lin0 (hom_linear (Xi y u))).
Qed.
End TangentTensor.
