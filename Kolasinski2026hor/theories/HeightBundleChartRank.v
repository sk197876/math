(** MK2, Lemma 4.4. In a coordinate chart of the normal
    bundle, the derivative of addition is invertible when
    the curvature-displacement product is below one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP EuclideanBundleUP EuclideanBlockLinearMaps
  FiniteCoordinates EuclideanLinearMaps EuclideanSubmanifoldUP
  NormMetric NormDifferentialUP NormDifferentialLinear NormOpenDomainLaws NormDifferentialInverseIdentities NormFiniteLinearBound
  TangentConeUP TangentConeBasic TangentOpenDomain TangentDifferentialImage
  PartialFunctionUP RelativeDifferentialUP RelativeDifferentialRestriction RelativeDifferentialUniqueness.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightShapeOperator HeightCurvatureSecondForm.
From MK2 Require Import NormalBundleAddition ShapeOperatorContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightBundleChartRank.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R (n+n)).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation GN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation H := (Hom X X).
Local Notation first := (@euclidean_first_block_map R n n).
Local Notation last := (@euclidean_last_block_map R n n).
Local Notation bundle := (@euclidean_normal_bundle R n).
Local Notation add := (@mk2_normal_bundle_addition R n).
Local Notation Tan M z := (norm_tangent_cone (N n) M z).

Lemma mk2_height_normal_chart_addition_inverse (M : set X) (V : set X) (T : set Z)
    (phi : Z -> X) (psi : X -> Z) (a : X)
    (D : Hom X Z) (E : Hom Z X) :
  @is_euclidean_submanifold R n m 2 M -> V a ->
  (forall z, V z -> T (psi z)) ->
  (forall z, V z -> bundle M (psi z)) ->
  (forall z, V z -> phi (psi z) = z) ->
  has_norm_differential (N n) (N (n+n)) V psi a D ->
  has_norm_differential (N (n+n)) (N n) T phi (psi a) E ->
  (forall B : X -> X -> X, @is_local_second_fundamental_form R n M (first (psi a)) B ->
    (mk2_second_fundamental_form_norm (Tan M (first (psi a))) B *
      (N n (last (psi a)))%:E < 1)%E) ->
  exists L : H, norm_bounded_linear (N n) (N n) L /\
    cancel (hom_comp add D) L /\ cancel L (hom_comp add D).
Proof.
move=> hM ha hT hBundle hInv hD hE hSmall.
have hpsi := hBundle a ha.
pose z := psi a.
have [B hB] := @allard_2_5_1_local_second_fundamental_form R n m M (first z) hM hpsi.1.
have [d [DF [Q [_ [_ [_ [hQT [hPair _]]]]]]]] :=
  @mk2_height_normal_shape_operator R n m M (first z) (last z) B hM hpsi.1 hpsi.2 hB.
have hQ t u (ht : Tan M (first z) t) (hu : Tan M (first z) u) : P (Q t) u = P (B t u) (last z).
  by rewrite hPair (height_projector_fixed hM hpsi.1 ht) (height_projector_fixed hM hpsi.1 hu).
have [L [hL hInj]] := @mk2_3_2_normal_bundle_addition_differential R n m M z B Q add
  hM hpsi hB (fun v _=>hom_addE first last v) (fun u _=>hQT u) hQ.
have hL' := @tangent_differential_restriction_exists R Z X (N (n+n)) (bundle M) z add.
have hLT w : norm_tangent_cone (N (n+n)) (bundle M) z (D w).
  have hTan : norm_tangent_cone (N n) V a w.
    by rewrite (norm_tangent_open_domain (GN n) (norm_differential_interior hD)).
  have hIm := @norm_differential_tangent_image R X Z (N n) (N (n+n)) (GN n) (GN (n+n))
    V V psi a D hD w hTan.
  apply: norm_tangent_mono _ hIm=> v [u [hu _] <-].
  exact: hBundle.
have hDleft := @norm_differentials_left_inverse R X Z (N n) (N (n+n))
  (GN n) (GN (n+n)) V T psi phi a D E hT hInv hD hE.
have hDinj : injective D.
  have hK w : E (D w) = w := congr1 (fun F : H=>F w) hDleft.
  by move=> u v huv; rewrite -(hK u) huv hK.
have hAddBound := @norm_finite_linear_bounded R Z X (N (n+n)) (N n) (GN (n+n)) (GN n)
  (n+n) (@coordinate_basis R (n+n)) (@coordinate_basisP R (n+n)) add.
have hAddD := @norm_differential_linear R Z X (N (n+n)) (N n) (GN (n+n)) (GN n)
  setT z add (@norm_full_domain_interior R Z (N (n+n)) z) hAddBound.
have [L0 hL0] := hL'.
have hRel : @has_relative_norm_differential R Z X (N (n+n)) (N n) (GN (n+n))
    (bundle M) (bundle M) add z L0.
  split; first exact (@subset_closure (real_norm_metric_space (GN (n+n))) (bundle M) z hpsi).
  exists setT,add,add; split=> //; split=> // v hv _; exact (conj hv (erefl _)).
have he : L = L0 := @relative_norm_differential_unique R Z X (N (n+n)) (N n)
  (GN (n+n)) (GN n) (bundle M) (bundle M) add z L L0 hL hRel.
have hAInj : injective (hom_comp add D).
  move=> s t; rewrite !hom_compE=> hst; apply: hDinj.
  apply: (hInj (hSmall B hB) _ _ (add (D s))).
  - rewrite he; apply/(hL0 _ _); by split=> //; exact: hLT.
  - rewrite he; apply/(hL0 _ _); by split; [exact: hLT | exact: esym hst].
have [J [hJ hJ']] := @euclidean_linear_inverse R n (hom_as_linear (hom_comp add D)) hAInj.
exists (hom_of_linear J); split.
- exact (@norm_finite_linear_bounded R X X (N n) (N n) (GN n) (GN n)
    n (@coordinate_basis R n) (@coordinate_basisP R n) (hom_of_linear J)).
- by split.
Qed.
End HeightBundleChartRank.
