(** MK2, Lemma 4.4. Use the normal bundle as an
    n-dimensional class-one submanifold and invert the
    addition map in its local coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric EuclideanBundleUP EuclideanBlockLinearMaps
  EuclideanSubmanifoldUP SubmanifoldNormalBundle SubmanifoldChartsUP SubmanifoldStraighteningCoordinates
  FiniteCoordinates NormFiniteLinearBound NormDifferentialUP NormClassOneUP NormRegularity
  NormRegularityOperations NormRegularityLocal NormClassZeroComposition NormClassOneFiniteAssembly
  NormDifferentialFiniteCalculus NormDifferentialDirectional TangentConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightBundleChartRank HeightLocalInverse.
From MK2 Require Import NormalBundleAddition ShapeOperatorContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightNormalGraphClass.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R (n+n)).
Local Notation H := (Hom X X).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation GN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation P := (@euclidean_first_block_map R n n).
Local Notation Q := (@euclidean_last_block_map R n n).
Local Notation Tan M z := (norm_tangent_cone (N n) M z).
Local Notation normal := (@euclidean_normal_bundle R n).
Local Notation add := (@mk2_normal_bundle_addition R n).

Theorem mk2_height_normal_graph_class_one (M U : set X) (zeta : X -> Z) :
  @is_euclidean_submanifold R n m 2 M ->
  norm_class_zero (N n) (N (n+n)) U zeta ->
  (forall y, U y -> normal M (zeta y)) ->
  (forall y, U y -> add (zeta y) = y) ->
  (forall y, U y -> forall B : X -> X -> X,
    @is_local_second_fundamental_form R n M (P (zeta y)) B ->
    (mk2_second_fundamental_form_norm (Tan M (P (zeta y))) B *
      (N n (Q (zeta y)))%:E < 1)%E) ->
  norm_class (GN n) (GN (n+n)) U zeta 1%N.
Proof.
move=> hM hZeta hBundle hAdd hSmall.
apply: norm_class_local_representatives=> c hc.
have hNormal := @submanifold_normal_bundle R n m 1 M hM.
have [T [V [phi [psi [hT [_ [hPhi [hPsi [hToV [hToT [hChart hInv]]]]]]]]]]] :=
  @submanifold_convex_coordinates R (n+n) n 1 (normal M) hNormal (zeta c) (hBundle c hc).
have [DPhi hDPhi] := (@norm_class_firstP R Z X (N (n+n)) (N n) (GN (n+n)) (GN n) T phi).1 hPhi.
have [DPsi hDPsi] := (@norm_class_firstP R X Z (N n) (N (n+n)) (GN n) (GN (n+n)) V psi).1 hPsi.
have hVB t (ht : V t) : normal M (psi t).
  have hi : (psi @` V) (psi t) by exists t.
  by rewrite hChart in hi; exact: hi.1.
pose F y := add (psi y).
pose G y := phi (zeta y).
pose U' := [set y | U y /\ T (zeta y)].
have hcU : U' c := conj hc (norm_domain_interior_member (GN (n+n)) hT).
have hGC : norm_class_zero (N n) (N n) U' G :=
  @norm_class_zero_composition R X Z X (N n) (N (n+n)) (N n) U T zeta phi
    hZeta (norm_class_one_zero hDPhi).
have hBack y (hy : U' y) : psi (G y) = zeta y.
  have hi : (psi @` V) (zeta y) by rewrite hChart; exact: conj (hBundle y hy.1) hy.2.
  have [t ht hEq] := hi.
  by rewrite /G -hEq (hInv t ht).
have hRight y (hy : U' y) : V (G y) /\ F (G y) = y.
  split; first exact (hToV _ hy.2).
  by rewrite /F hBack // hAdd //; exact: hy.1.
have hBound := @norm_finite_linear_bounded R Z X (N (n+n)) (N n) (GN (n+n)) (GN n)
  (n+n) (@coordinate_basis R (n+n)) (@coordinate_basisP R (n+n)) add.
have [DF hDF] := @norm_class_one_bounded_postcompose R X Z X
  (N n) (N (n+n)) (N n) (GN n) (GN (n+n)) (GN n) V psi add hBound (ex_intro _ DPsi hDPsi).
have hDerivative x (hx : V x) : DF x = hom_comp add (DPsi x).
  have hD1 := norm_class_one_differential hDF hx.
  have hD2 := @norm_differential_postcompose R X Z X (N n) (N (n+n)) (N n) (GN n) V psi x
    (DPsi x) add (norm_class_one_differential hDPsi hx) hBound.
  exact (@norm_differential_unique R X X (N n) (N n) (GN n) (GN n) V F x _ _ hD1 hD2).
have hInvertible y (hy : U' y) : exists E : H, norm_bounded_linear (N n) (N n) E /\
    cancel (DF (G y)) E /\ cancel E (DF (G y)).
  have hGV := (hRight y hy).1.
  rewrite (hDerivative _ hGV).
  have hD1 := norm_class_one_differential hDPsi hGV.
  have hD2 := norm_class_one_differential hDPhi (hToT (G y) hGV).
  have hSmall' B (hB : @is_local_second_fundamental_form R n M (P (psi (G y))) B) :
      (mk2_second_fundamental_form_norm (Tan M (P (psi (G y)))) B *
        (N n (Q (psi (G y))))%:E < 1)%E.
    rewrite hBack // in hB *.
    exact (@hSmall y hy.1 B hB).
  exact (@mk2_height_normal_chart_addition_inverse R n m M V T phi psi (G y)
    (DPsi (G y)) (DPhi (psi (G y))) hM hGV hToT hVB hInv hD1 hD2 hSmall').
have [W [_ [hcW [hWU hG1]]]] := @mk2_height_local_continuous_right_inverse R n V U' F G DF c
  hDF hGC hcU hRight hInvertible.
exists W, (fun y=>psi (G y)); split=> //; split; first by move=> y hy; exact: (hWU y hy).1.
split; last by move=> y hy; exact: hBack y (hWU y hy).
apply: (@norm_class_compose_on R X X Z (N n) (N n) (N (n+n)) (GN n) (GN n) (GN (n+n)) W V G psi 1%N).
- by move=> y hy; exact: (hRight y (hWU y hy)).1.
- exact: (@norm_class_firstP R X X (N n) (N n) (GN n) (GN n) W G).2 hG1.
- exact hPsi.
Qed.
End HeightNormalGraphClass.
