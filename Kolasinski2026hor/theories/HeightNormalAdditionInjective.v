(** MK2, Remark 4.2. Near a zero normal vector the addition
    map is injective on the normal bundle. This is the same
    inverse-function argument as in Lemma 4.4. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric EuclideanBundleUP EuclideanBlockLinearMaps
  EuclideanSubmanifoldUP SubmanifoldNormalBundle SubmanifoldChartsUP SubmanifoldStraighteningCoordinates
  FiniteCoordinates NormFiniteLinearBound NormDifferentialUP NormClassOneUP NormRegularity
  NormClassOneFiniteAssembly NormDifferentialFiniteCalculus NormDifferentialDirectional
  NormClassOneInverseBall NormOpenDomainLaws NormOpenPreimage NormBoundedLinearTopology
  EuclideanOwnNormCompleteness TangentConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightBundleChartRank.
From MK2 Require Import NormalBundleAddition ShapeOperatorContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightNormalAdditionInjective.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R (n+n)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation GN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation P := (@euclidean_first_block_map R n n).
Local Notation Q := (@euclidean_last_block_map R n n).
Local Notation Tan M z := (norm_tangent_cone (N n) M z).
Local Notation normal := (@euclidean_normal_bundle R n).
Local Notation add := (@mk2_normal_bundle_addition R n).

Lemma mk2_height_local_normal_addition_injective (M : set X) (z : Z) :
  @is_euclidean_submanifold R n m 2 M -> normal M z ->
  (forall B : X -> X -> X, @is_local_second_fundamental_form R n M (P z) B ->
    (mk2_second_fundamental_form_norm (Tan M (P z)) B * (N n (Q z))%:E < 1)%E) ->
  exists W : set Z, norm_domain_interior (N (n+n)) W z /\
    forall a b, normal M a -> normal M b -> W a -> W b -> add a = add b -> a = b.
Proof.
move=> hM hz hSmall.
have hNormal := @submanifold_normal_bundle R n m 1 M hM.
have [T [V [phi [psi [hT [_ [hPhi [hPsi [hToV [hToT [hChart hInv]]]]]]]]]]] :=
  @submanifold_convex_coordinates R (n+n) n 1 (normal M) hNormal z hz.
have [DPhi hDPhi] := (@norm_class_firstP R Z X (N (n+n)) (N n) (GN (n+n)) (GN n) T phi).1 hPhi.
have [DPsi hDPsi] := (@norm_class_firstP R X Z (N n) (N (n+n)) (GN n) (GN (n+n)) V psi).1 hPsi.
have hVB t (ht : V t) : normal M (psi t).
  have hi : (psi @` V) (psi t) by exists t.
  by rewrite hChart in hi; exact: hi.1.
have hBack a (ha : normal M a) (haT : T a) : psi (phi a) = a.
  have hi : (psi @` V) a by rewrite hChart; exact: conj ha haT.
  have [t ht hEq] := hi.
  by rewrite -hEq (hInv t ht).
pose a0 := phi z.
have hzT := norm_domain_interior_member (GN (n+n)) hT.
have ha0 := hToV z hzT.
have hBack0 := hBack z hz hzT.
pose F y := add (psi y).
have hBound := @norm_finite_linear_bounded R Z X (N (n+n)) (N n) (GN (n+n)) (GN n)
  (n+n) (@coordinate_basis R (n+n)) (@coordinate_basisP R (n+n)) add.
have [DF hDF] := @norm_class_one_bounded_postcompose R X Z X
  (N n) (N (n+n)) (N n) (GN n) (GN (n+n)) (GN n) V psi add hBound (ex_intro _ DPsi hDPsi).
have hD1 := norm_class_one_differential hDF ha0.
have hD2 := @norm_differential_postcompose R X Z X (N n) (N (n+n)) (N n) (GN n) V psi a0
  (DPsi a0) add (norm_class_one_differential hDPsi ha0) hBound.
have hDerivative := @norm_differential_unique R X X (N n) (N n) (GN n) (GN n) V F a0 _ _ hD1 hD2.
have [E [hE [hED hDE]]] := @mk2_height_normal_chart_addition_inverse R n m M V T phi psi a0
  (DPsi a0) (DPhi (psi a0)) hM ha0 hToT hVB hInv (norm_class_one_differential hDPsi ha0)
  (norm_class_one_differential hDPhi (hToT a0 ha0))
  (ltac:(by rewrite hBack0)).
rewrite -hDerivative in hED hDE.
have [r [s [K [hr [_ [_ [_ [_ [hInj _]]]]]]]]] :=
  @norm_class_one_inverse_ball R X X (N n) (N n) (GN n) (GN n) (@euclidean_own_norm_complete R n)
    V F DF a0 E hDF ha0 hE hED hDE.
pose C := [set x : real_norm_metric_space (GN n) | N n (x-a0)<r].
have hC : open C.
  rewrite openE=> x hx.
  apply/(@norm_domain_interior_neighbourhood R X (N n) (GN n)).
  exact: (@norm_open_ball_domain_interior R X (N n) (GN n) a0 r x hx).
pose W := [set x | T x /\ C (phi x)].
have hW := @norm_class_zero_open_preimage R Z X (N (n+n)) (N n) (GN (n+n)) (GN n)
  T C phi (norm_class_one_zero hDPhi) hC.
have hzW : W z by split=> //; rewrite /C /= /a0 subrr inner_norm0.
exists W; split.
- apply/(@norm_domain_interior_neighbourhood R Z (N (n+n)) (GN (n+n))).
  exact: open_nbhs_nbhs (conj hW hzW).
- move=> a b ha hb [haT haC] [hbT hbC] hEq.
  have hEq' : F (phi a) = F (phi b) by rewrite /F (hBack a ha haT) (hBack b hb hbT).
  have h := hInj _ _ (ltW haC) (ltW hbC) hEq'.
  by rewrite -(hBack a ha haT) -(hBack b hb hbT) h.
Qed.
End HeightNormalAdditionInjective.
