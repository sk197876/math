(** MK2, Lemma 4.4. The normal graph, nearest point and
    normal displacement have class one on the open tube. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP EuclideanBundleUP EuclideanBlockLinearMaps
  EuclideanSubmanifoldUP FiniteCoordinates NormFiniteLinearBound NormClassOneUP
  NormClassOneFiniteAssembly NormRegularity NormRegularityOperations TangentConeUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From Federer1959 Require Import NearestPointContinuity NearestPointNormalGraph.
From MK2 Require Import HeightCurvatureSecondForm HeightTube HeightNormalGraphClass.
From MK2 Require Import ShapeOperatorContraction HeightCurvatureBound NormalBundleAddition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightNearestClass.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R (n+n)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation GN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation K := (@mk2_height_curvature_bound R n m).
Local Notation U := (@mk2_height_tube R n m).
Local Notation zeta := (@federer1959_nearest_normal_graph R n).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation P := (@euclidean_first_block_map R n n).
Local Notation Q := (@euclidean_last_block_map R n n).
Local Notation normal := (@euclidean_normal_bundle R n).
Local Notation Tan M z := (norm_tangent_cone (N n) M z).

Definition mk2_height_normal_displacement (M : set X) (x : X) : X := x-npp M x.

Lemma mk2_height_nearest_normal_graph_class_one (M : set X) :
  @mk2_4_1_height_setup R n m M ->
  norm_class (GN n) (GN (n+n)) (U M) (zeta M) 1%N.
Proof.
move=> [hM hK].
apply: (@mk2_height_normal_graph_class_one R n m M (U M) (zeta M) hM).
- exact: mk2_height_tube_normal_graph_class_zero.
- by move=> y hy; exact: federer1959_nearest_normal_graph_member (mk2_height_tube_nearest hy).
- move=> y hy; rewrite /mk2_normal_bundle_addition hom_addE.
  exact: federer1959_nearest_normal_graph_adds.
- move=> y hy B hB.
  have hx : M (P (zeta M y)) := (federer1959_nearest_normal_graph_member (mk2_height_tube_nearest hy)).1.
  have hUpper : (mk2_second_fundamental_form_norm (Tan M (P (zeta M y))) B <= K M)%E.
    rewrite (mk2_4_2_curvature_second_form hM).
    apply: ereal_sup_ubound; right.
    by exists (P (zeta M y)), B.
  have hprod := @mk2_height_tube_curvature_product R n m M y hK hy.
  have [_ hQ] := federer1959_nearest_normal_graph_blocks M y.
  rewrite hQ.
  apply: le_lt_trans _ hprod.
  apply: lee_wpmul2r hUpper.
  by rewrite lee_fin inner_norm_nonnegative.
Qed.

Theorem mk2_height_nearest_class_one (M : set X) :
  @mk2_4_1_height_setup R n m M ->
  norm_class (GN n) (GN n) (U M) (npp M) 1%N /\
  norm_class (GN n) (GN n) (U M) (mk2_height_normal_displacement M) 1%N.
Proof.
move=> hM.
have hZ := mk2_height_nearest_normal_graph_class_one hM.
have hZ1 := (@norm_class_firstP R X Z (N n) (N (n+n)) (GN n) (GN (n+n)) (U M) (zeta M)).1 hZ.
have hLinear (L : Hom Z X) := @norm_finite_linear_bounded R Z X (N (n+n)) (N n) (GN (n+n)) (GN n)
  (n+n) (@coordinate_basis R (n+n)) (@coordinate_basisP R (n+n)) L.
have hClass (L : Hom Z X) := (@norm_class_firstP R X X (N n) (N n) (GN n) (GN n) (U M) (fun x=>L (zeta M x))).2
  (@norm_class_one_bounded_postcompose R X Z X (N n) (N (n+n)) (N n) (GN n) (GN (n+n)) (GN n)
    (U M) (zeta M) L (hLinear L) hZ1).
split; apply: norm_class_domain_agreement.
- by move=> x _; exact: (federer1959_nearest_normal_graph_blocks M x).1.
- exact: (hClass P).
- by move=> x _; exact: (federer1959_nearest_normal_graph_blocks M x).2.
- exact: (hClass Q).
Qed.
End HeightNearestClass.
