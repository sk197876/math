(** MK2, Lemma 3.2(1). The image of L_a(v) has the dimension of
    the tangent space to the normal bundle. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Bilinear Hom ModuleQuotient GrassmannSubspaces
  GrassmannAbbreviations EuclideanInnerProduct InnerProductUP InnerNorm HilbertFormCompactness
  FiniteCoordinates EuclideanBlockLinearMaps GrassmannNormalProduct GrassmannInjectiveImage
  GrassmannDimensionInclusion EuclideanSubmanifoldUP SubmanifoldNormalBundle
  SubmanifoldTangentPlane EuclideanBundleUP TangentConeUP NormalConeUP.
From MK2 Require Import NormalFrameShapeDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalBundleTangentImage.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R (n+n)).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm (@euclidean_inner_productP R (n+n))).
Local Notation p := (@euclidean_first_block_map R n n).
Local Notation q := (@euclidean_last_block_map R n n).
Local Notation i := (@euclidean_first_injection_map R n n).
Local Notation j := (@euclidean_last_injection_map R n n).
Local Notation Tan M a := (norm_tangent_cone N M a).
Local Notation Nor M a := (inner_normal_cone N P M a).
Local Notation Bundle M := (@euclidean_normal_bundle R n M).

(** Source for [mk2_normal_bundle_linear_model]: MK2 3.2, the
    displayed linear map L_a(v)(t,w) = (t,w-Q_a(v)t). The expression
    extends to the two ambient blocks; its domain in the statement
    is the product of the tangent and normal spaces at a. *)
Definition mk2_normal_bundle_linear_model (Q : Hom X X) : Hom Y Y :=
  hom_comp i p + hom_comp j (q - hom_comp Q p).

(** Source for [mk2_normal_bundle_linear_model_blocks]: MK2 3.2,
    evaluation of the two blocks in the definition of L_a(v). *)
Lemma mk2_normal_bundle_linear_model_blocks (Q : Hom X X) (z : Y) :
  p (mk2_normal_bundle_linear_model Q z) = p z /\
  q (mk2_normal_bundle_linear_model Q z) = q z-Q (p z).
Proof.
have hE : mk2_normal_bundle_linear_model Q z = i (p z)+j (q z-Q (p z)).
  rewrite /mk2_normal_bundle_linear_model hom_addE !hom_compE.
  change (i (p z)+j (q z-hom_comp Q p z) = i (p z)+j (q z-Q (p z))).
  by rewrite hom_compE.
have hp1 y : p (i y) = y := @euclidean_first_block_injectionK R n n y.
have hp2 y : p (j y) = 0 := @euclidean_first_block_last_injection R n n y.
have hq1 y : q (i y) = 0 := @euclidean_last_block_first_injection R n n y.
have hq2 y : q (j y) = y := @euclidean_last_block_injectionK R n n y.
rewrite hE (linD (hom_linear p)) (linD (hom_linear q)) hp1 hp2 hq1 hq2 addr0 add0r.
by [].
Qed.

(** Source for [mk2_normal_bundle_linear_model_injective]: MK2 3.2(1),
    the injectivity of L_a(v). The first block determines t, then the
    second determines w. *)
Lemma mk2_normal_bundle_linear_model_injective Q :
  injective (mk2_normal_bundle_linear_model Q).
Proof.
move=> u v he.
have [hpU hqU] := mk2_normal_bundle_linear_model_blocks Q u.
have [hpV hqV] := mk2_normal_bundle_linear_model_blocks Q v.
have hpE : p u = p v by rewrite -hpU -hpV he.
have hqE : q u = q v.
  have heq := eq_trans (esym hqU) (eq_trans (congr1 q he) hqV).
  rewrite hpE in heq.
  have hh := congr1 (fun x : X=>x+Q (p v)) heq.
  by rewrite !subrK in hh.
have hd (x : Y) : x = i (p x)+j (q x) := @euclidean_block_linear_decomposition R n n x.
by rewrite (hd u) (hd v) hpE hqE.
Qed.

(** Source for [mk2_normal_bundle_dimension_image]: MK2 3.2(1),
    the final dimension argument. Apply Federer 3.1.21 to the
    normal bundle, and compare its tangent plane with the injective
    image of the tangent-normal product. *)
Theorem mk2_normal_bundle_dimension_image (M : set X) (a0 : Y) (Q : Hom X X) :
  @is_euclidean_submanifold R n m 2 M -> Bundle M a0 ->
  (forall z,Tan M (p a0) (p z) -> Nor M (p a0) (q z) ->
    norm_tangent_cone NY (Bundle M) a0 (mk2_normal_bundle_linear_model Q z)) ->
  forall w, norm_tangent_cone NY (Bundle M) a0 w <->
    exists z, Tan M (p a0) (p z) /\ Nor M (p a0) (q z) /\ mk2_normal_bundle_linear_model Q z = w.
Proof.
move=> hM ha hIncl w.
have hMa : M (p a0) := ha.1.
have [T hT] := @submanifold_tangent_plane R n m 2 M (p a0) isT hM hMa.
have [H hH] := @grassmann_normal_product_exists R n m T.
have hDom z : grassmann_val H z <-> Tan M (p a0) (p z) /\ Nor M (p a0) (q z).
  rewrite hH.
  have he := (@mk2_submanifold_normal_pairing R n m M (p a0) (q z) hM hMa).
  rewrite he hT; split=> [[h1 h2]|[h1 h2]]; split=> // x hx;
    by rewrite (inner_symmetric hP); exact: h2.
have [J hJ] := @grassmann_injective_image R Y Y n H (mk2_normal_bundle_linear_model Q) (n+n)
  (@coordinate_basis R (n+n)) (@coordinate_basisP R (n+n)) (@mk2_normal_bundle_linear_model_injective Q).
have [W hW] := @submanifold_tangent_plane R (n+n) n 1 (Bundle M) a0 isT
  (@submanifold_normal_bundle R n m 1 M hM) ha.
have hJW y : grassmann_val J y -> grassmann_val W y.
  change ((grassmann_val J : set Y) y -> (grassmann_val W : set Y) y).
  rewrite hJ -hW.
  move=> [z /hDom [hz1 hz2] <-].
  exact: hIncl z hz1 hz2.
have hImage := @grassmann_equal_dimension_inclusion R Y n J W hJW w.
change ((grassmann_val J : set Y) w <-> (grassmann_val W : set Y) w) in hImage.
rewrite hJ -hW in hImage.
apply: iff_trans (iff_sym hImage) _.
split.
- move=> [z /hDom [hz1 hz2] hz3]; by exists z.
move=> [z [hz1 [hz2 hz3]]].
exists z; last exact hz3.
exact ((hDom z).2 (conj hz1 hz2)).
Qed.
End NormalBundleTangentImage.
