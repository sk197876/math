(** MK2, Lemma 3.2(2). The relative differential of the addition
    map on the normal bundle is injective under the curvature bound. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal ereal topology.
From Federer Require Import TensorUP Bilinear Hom ModuleQuotient GrassmannSubspaces
  GrassmannAbbreviations EuclideanInnerProduct InnerProductUP InnerProductLaws InnerNorm
  HilbertFormCompactness FiniteCoordinates EuclideanBlockLinearMaps EuclideanBundleUP
  EuclideanSubmanifoldUP SubmanifoldNormalBundle SubmanifoldTangentPlane TangentConeUP
  NormMetric NormDifferentialUP NormDifferentialLinear NormFiniteLinearBound
  NormLinearDomainLaws NormOpenDomainLaws PartialFunctionUP RelativeDifferentialUP RelativeDifferentialRestriction.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From MK2 Require Import NormalFrameShapeDerivative NormalBundleTangentImage
  NormalBundleTangent ShapeOperatorContraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalBundleAddition.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R (n+n)).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation p := (@euclidean_first_block_map R n n).
Local Notation q := (@euclidean_last_block_map R n n).
Local Notation Tan M a := (norm_tangent_cone (N n) M a).
Local Notation Bundle M := (@euclidean_normal_bundle R n M).

(** Source for [mk2_normal_bundle_addition]: MK2 3.2, the displayed
    map psi(a,v) = a+v, written as the sum of the two block projections. *)
Definition mk2_normal_bundle_addition : Hom Y X := p+q.

(** Source for [mk2_3_2_normal_bundle_addition_differential]: MK2 3.2(2),
    the relative differential of psi and its injectivity. Its domain
    is the actual bundle tangent cone. Use the tangent image from (1),
    orthogonality of tangent and normal components, and the strict
    norm bound of Q_a(v) to prove the differential is univalent. *)
Theorem mk2_3_2_normal_bundle_addition_differential (M : set X) (a0 : Y)
    (b : X -> X -> X) (Q : Hom X X) (psi : Y -> X) :
  @is_euclidean_submanifold R n m 2 M -> Bundle M a0 ->
  @is_local_second_fundamental_form R n M (p a0) b ->
  (forall z,Bundle M z -> psi z = p z+q z) ->
  (forall t,Tan M (p a0) t -> Tan M (p a0) (Q t)) ->
  (forall t u,Tan M (p a0) t -> Tan M (p a0) u -> P (Q t) u = P (b t u) (q a0)) ->
  exists L : partial_function Y X,
    @has_relative_norm_differential R Y X (N (n+n)) (N n) (hN (n+n))
      (Bundle M) (Bundle M) psi a0 L /\
    ((mk2_second_fundamental_form_norm (Tan M (p a0)) b * (N n (q a0))%:E < 1)%E ->
    forall s t y, partial_function_graph L s y -> partial_function_graph L t y -> s = t).
Proof.
move=> hM ha hb hPsi hQT hQ.
pose add := mk2_normal_bundle_addition.
have hAdd z : add z = p z+q z by rewrite /add /mk2_normal_bundle_addition hom_addE.
have hBound := @norm_finite_linear_bounded R Y X (N (n+n)) (N n) (hN (n+n)) (hN n)
  (n+n) (@coordinate_basis R (n+n)) (@coordinate_basisP R (n+n)) add.
have hD := @norm_differential_linear R Y X (N (n+n)) (N n) (hN (n+n)) (hN n)
  setT a0 add (norm_full_domain_interior (N (n+n)) a0) hBound.
have [L hL] := @tangent_differential_restriction_exists R Y X (N (n+n)) (Bundle M) a0 add.
exists L; split.
- split; first exact (@subset_closure (real_norm_metric_space (hN (n+n))) (Bundle M) a0 ha).
  exists setT,add,add; split; first exact hD.
  split; last exact hL.
  by move=> z hz _; split=> //; rewrite hAdd hPsi.
move=> hSmall s t y /hL [hs hsy] /hL [ht hty].
have [S hS] := @submanifold_tangent_plane R (n+n) n 1 (Bundle M) a0 isT
  (@submanifold_normal_bundle R n m 1 M hM) ha.
pose v := s-t.
have hv : norm_tangent_cone (N (n+n)) (Bundle M) a0 v.
  rewrite hS in hs ht *; exact: subspace_sub hs ht.
have hzero : add v = 0.
  by rewrite /v -[add _]hom_as_linearE linearB !hom_as_linearE hsy hty subrr.
have [z [hz1 [hz2 hz3]]] := (@mk2_3_2_normal_bundle_tangent R n m M a0 b Q hM ha hb hQT hQ v).1 hv.
have [hpz hqz] := @mk2_normal_bundle_linear_model_blocks R n Q z.
rewrite hz3 in hpz hqz.
have hvE : p z + (q z-Q (p z)) = 0 by move: hzero; rewrite hAdd hpz hqz.
pose d := p z-Q (p z).
have [T hT] := @submanifold_tangent_plane R n m 2 M (p a0) isT hM ha.1.
have hd : Tan M (p a0) d.
  have hzQ := hQT (p z) hz1.
  rewrite hT in hz1 hzQ *; exact: subspace_sub hz1 hzQ.
have hdw : P d (q z) = 0.
  exact ((@mk2_submanifold_normal_pairing R n m M (p a0) (q z) hM ha.1).1 hz2 d hd).
have hd0 : d = 0.
  have he : d+q z = 0 by rewrite /d addrAC -addrA; exact hvE.
  have hh := congr1 (P d) he.
  rewrite (bilDr (inner_bilinear hP)) hdw addr0 (bil0r (inner_bilinear hP)) in hh.
  apply/eqP; by rewrite -(inner_self_eq0 hP) hh.
have hqE : Q (p z) = p z.
  apply/eqP; rewrite eq_sym -subr_eq0; change (d == 0).
  by rewrite hd0.
have hpE : p z = 0.
  case: (eqVneq (p z) (0 : X))=> // hpN.
  exfalso.
  have hC := @mk2_shape_operator_strict_contraction R n (grassmann_val T) b Q (q a0).
  have hQC u : grassmann_val T u -> grassmann_val T (Q u) by move=> hu; rewrite -hT in hu *; exact: hQT.
  have hPair u w : grassmann_val T u -> grassmann_val T w -> P (Q u) w = P (b u w) (q a0).
    by rewrite -hT; exact: hQ.
  have htT : grassmann_val T (p z) by move: hz1; rewrite hT.
  have hSmall' : (mk2_second_fundamental_form_norm (grassmann_val T) b * (N n (q a0))%:E < 1)%E.
    by move: hSmall; rewrite hT.
  by have h := hC hQC hPair hSmall' (p z) htT hpN; rewrite hqE ltxx in h.
have hqE0 : q z = 0 by move: hvE; rewrite hqE hpE add0r subr0.
have hv0 : v = 0.
  have hBlocks : v = @euclidean_first_injection_map R n n (p v) +
      @euclidean_last_injection_map R n n (q v) := @euclidean_block_linear_decomposition R n n v.
  rewrite hBlocks hpz hqz hqE hpE hqE0 subrr.
  change (hom_as_linear (@euclidean_first_injection_map R n n) 0 +
    hom_as_linear (@euclidean_last_injection_map R n n) 0 = 0).
  by rewrite !linear0 addr0.
apply/eqP; by rewrite -subr_eq0 -/v hv0.
Qed.
End NormalBundleAddition.
