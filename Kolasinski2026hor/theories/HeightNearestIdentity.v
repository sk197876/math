(** MK2, Remark 4.2 and Lemma 4.4. The differential of the
    nearest point has tangent image. Its difference from
    the tangent projector is the normal evaluation of the
    differential of that projector along the nearest point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerNearestUP InnerProductUP HilbertFormCompactness RealNormUP
  EuclideanHomOperator FiniteCoordinates EuclideanSubmanifoldUP GrassmannSubspaces
  GrassmannHomogeneousSpace ModuleQuotient SubspaceCarrier TangentConeUP TangentConeBasic
  TangentOpenDomain TangentDifferentialImage NormalConeUP NormDifferentialUP NormClassOneUP
  NormDifferentialLinear NormDifferentialSubtraction.
From Federer1959 Require Import NearestPointDisplacements NearestPointNormal.
From Allard Require Import AllardFiniteTangentProjector.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightCurvatureSecondForm HeightNearestCalculus HeightNearestClass.
From MK2 Require Import NormalFrameShapeDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightNearestIdentity.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation GN := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation Tan M z := (norm_tangent_cone N M z).
Local Notation Nor M z := (inner_normal_cone N P M z).
Local Notation Unp := (@federer1959_unp R n).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation alpha := (@mk2_height_normal_displacement R n).
Local Notation Id := (hom_of_linear (linear_id X)).

Lemma mk2_height_normal_in_projector_kernel (M : set X) x v :
  @is_euclidean_submanifold R n m 2 M -> M x -> Nor M x v -> tau M x v = 0.
Proof.
move=> hM hx hv.
have [_ [W [hW [hWmem hPerp]]]] :=
  @allard_finite_tangent_projector_specification R n m M 2%N x (ltac:(by [])) hM hx.
apply: (@grassmann_perpendicular_member_zero R X P hP m W _ (hWmem v))=> t ht.
have he := @hPerp v t ht.
have hw0 := (@mk2_submanifold_normal_pairing R n m M x v hM hx).1 hv t (ltac:(by rewrite hW)).
apply/eqP; move/eqP: he; by rewrite (bilBl (inner_bilinear hP)) (inner_symmetric hP v t) hw0 sub0r oppr_eq0.
Qed.

Lemma mk2_height_nearest_at_member (M : set X) x :
  M x -> npp M x = x.
Proof.
move=> hx.
have hNear : is_inner_nearest hP x M x.
  split=> // y hy; by rewrite subrr inner_norm0 inner_norm_nonnegative.
have hP' : Unp M x.
  exists x; split=> // y hy.
  have h := inner_nearest_minimal_law hy hx.
  rewrite subrr inner_norm0 le_eqVlt (le_gtF (inner_norm_nonnegative hP _)) orbF in h.
  by move: h; rewrite inner_norm_eq0 subr_eq0=> /eqP <-.
exact (esym ((federer1959_nearest_point_specification hP').2 x hNear)).
Qed.

Lemma mk2_height_displacement_differential (M A : set X) x (D : H) :
  has_norm_differential N N A (npp M) x D ->
  has_norm_differential N N A (alpha M) x (Id-D).
Proof.
move=> hD.
have hId : norm_bounded_linear N N Id.
  exists 1; split; first exact: ler01.
  by move=> y; rewrite hom_of_linearE mul1r.
have hL := @norm_differential_linear R X X N N GN GN A x Id (norm_differential_interior hD) hId.
exact: (@norm_differential_subtract R X X N N GN GN A _ _ x Id D hL hD).
Qed.

Lemma mk2_height_nearest_differential_tangent (M A : set X) x (D : H) :
  (forall y, A y -> Unp M y) ->
  has_norm_differential N N A (npp M) x D ->
  forall u, Tan M (npp M x) (D u).
Proof.
move=> hA hD u.
have ht : norm_tangent_cone N A x u by
  rewrite (norm_tangent_open_domain GN (norm_differential_interior hD)).
have hi := @norm_differential_tangent_image R X X N N GN GN A A (npp M) x D hD u ht.
apply: norm_tangent_mono _ hi=> _ [y [hy _] <-].
exact: inner_nearest_member_law (federer1959_nearest_point_specification (hA y hy)).1.
Qed.

(** The derivative of the identity <alpha(x), tau(npp(x))> = 0 of
    Lemma 4.4, expressed through the differential of the
    displacement, as in the manuscript. *)
Lemma mk2_height_displacement_normality (M A B : set X) (F : X -> H)
    (x : X) (D : H) (DF : Hom X H) :
  @is_euclidean_submanifold R n m 2 M ->
  (forall y, A y -> Unp M y) ->
  (forall y, A y -> B (npp M y)) ->
  (forall y, M y -> B y -> F y = tau M y) ->
  has_norm_differential N N A (npp M) x D ->
  has_norm_differential N ON B F (npp M x) DF ->
  forall u, F (npp M x) ((Id-D) u) + DF (D u) (alpha M x) = 0.
Proof.
move=> hM hA hB hF hD hDF u.
pose p := npp M.
have hNear y (hy : A y) := (federer1959_nearest_point_specification (hA y hy)).1.
have hMem y (hy : A y) := inner_nearest_member_law (hNear y hy).
have hN y (hy : A y) : F (p y) (alpha M y) = 0.
  rewrite /p (hF _ (hMem y hy) (hB y hy)).
  exact (@mk2_height_normal_in_projector_kernel M (npp M y) (alpha M y)
    hM (hMem y hy) (federer1959_nearest_point_normal (hNear y hy))).
exact: (@mk2_height_differential_normality R n A B p (alpha M) F x D (Id-D) DF hB hN hD
  (mk2_height_displacement_differential hD) hDF u).
Qed.

Lemma mk2_height_nearest_differential_identity (M A B : set X) (F : X -> H)
    (x : X) (D : H) (DF : Hom X H) :
  @is_euclidean_submanifold R n m 2 M ->
  (forall y, A y -> Unp M y) ->
  (forall y, A y -> B (npp M y)) ->
  (forall y, M y -> B y -> F y = tau M y) ->
  has_norm_differential N N A (npp M) x D ->
  has_norm_differential N ON B F (npp M x) DF ->
  forall u, D u = F (npp M x) u + DF (D u) (alpha M x).
Proof.
move=> hM hA hB hF hD hDF u.
have hx := norm_domain_interior_member GN (norm_differential_interior hD).
have hMem := inner_nearest_member_law (federer1959_nearest_point_specification (hA x hx)).1.
have hDiff := mk2_height_displacement_normality hM hA hB hF hD hDF u.
have hTan := mk2_height_nearest_differential_tangent hA hD u.
have hFix : F (npp M x) (D u) = D u.
  rewrite (hF _ hMem (hB x hx)).
  exact: height_projector_fixed hM hMem hTan.
rewrite (linB (hom_eval_linear u)) hom_of_linearE /= (linB (hom_linear (F (npp M x)))) hFix in hDiff.
have he := congr1 (fun w : X => w + D u) hDiff.
change ((F (npp M x) u-D u+DF (D u) (alpha M x))+D u = 0+D u) in he.
by rewrite add0r addrAC subrK in he; exact: esym he.
Qed.
End HeightNearestIdentity.
