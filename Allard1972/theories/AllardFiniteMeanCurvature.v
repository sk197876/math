(** Allard (1972), 2.5(2) and the trace formula of 2.5(3), p. 423,
    for submanifolds of class two. The local normal test fields of
    2.5(1) characterise the trace independently of the tangent frame. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws HilbertFormCompactness InnerNorm FiniteCoordinates FiniteSpans OrthonormalFamilies
  HomInner GrassmannSubspaces ModuleQuotient SubspaceCarrier GrassmannHomogeneousSpace
  EuclideanSubmanifoldUP TangentConeUP NormalConeUP NormDifferentialUP
  PartialFunctionUP PartialFunctionExtensionSealed.
From Allard Require Import AllardSecondFundamentalForm AllardFiniteSecondFundamentalForm
  AllardFiniteSecondFundamentalFormUnique AllardFiniteTangentProjector AllardOrthogonalProjectors
  AllardGrassmannSubspaces AllardHomInnerProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AllardFiniteMeanCurvature.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation N := (inner_norm hP).
Local Notation IP := (hom_inner hP hP bP).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation Tan M a := (norm_tangent_cone N M a).
Local Notation Nor M a := (inner_normal_cone N P M a).

Lemma allard_finite_tangent_projector_rank (M : set X) k (a : X) :
  (1<=k)%N -> @is_euclidean_submanifold R n m k M -> M a ->
  is_orthogonal_projector hP bP m (tau M a).
Proof.
move=> hk hM ha.
have [_ [W [hW hT]]] := @allard_finite_tangent_projector_specification R n m M k a hk hM ha.
pose T := @grassmann_projection R Y X (@euclidean_inner_product R m) P
  (@euclidean_inner_productP R m) hP m (@coordinate_basis R m) (@coordinate_basisP R m) W.
have hPT : is_grassmann_projection P W T := grassmann_projectionP _ _ _ _.
have -> : tau M a = T := grassmann_projection_unique hP hT hPT.
exact: (@grassmann_projection_orthogonal_projector R X P hP n
  (@coordinate_basis R n) bP m W).
Qed.

Definition allard_is_finite_mean_curvature (M : set X) (a h : X) : Prop :=
  (forall u, Tan M a u -> P u h=0) /\
  forall (W : set X) G L,
    (forall x u, M x -> W x -> Tan M x u -> P u (G x)=0) ->
    has_norm_differential N N W G a L ->
    IP (hom_comp L (tau M a)) (tau M a) = -P (G a) h.

Lemma allard_finite_mean_curvature_frame (M : set X) (a : X)
    (b : X -> X -> X) (e : 'I_m -> X) :
  @is_euclidean_submanifold R n m 2 M -> M a ->
  @is_local_second_fundamental_form R n M a b ->
  orthonormal_family P e -> tau M a = frame_projector hP e ->
  allard_is_finite_mean_curvature M a (\sum_i b (e i) (e i)).
Proof.
move=> hM ha [_ _ hN hD] he hT.
have [_ [W [hW [hMem _]]]] :=
  @allard_finite_tangent_projector_specification R n m M 2%N a isT hM ha.
have hFix i : tau M a (e i) = e i.
  rewrite hT frame_projectorE (bigD1 i) //= he eqxx scale1r big1 ?addr0 //.
  by move=> j /negPf hji; rewrite he eq_sym hji scale0r.
have hE i : Tan M a (e i) by rewrite -hFix hW; exact: hMem.
split.
- move=> u hu; rewrite (inner_sumr hP).
  apply: big1=> i _; exact: (hN (e i) (e i) u (hE i) (hE i) hu).
move=> U G L hG hDG.
rewrite [X in IP _ X = _]hT (frame_projector_hom_inner hP bP) (inner_sumr hP) -sumrN.
apply: eq_bigr=> i _.
by rewrite hom_compE hFix (inner_symmetric hP (L (e i)))
  (hD U G L (e i) (e i) hG hDG (hE i) (hE i)) (inner_symmetric hP (b (e i) (e i))).
Qed.

Lemma allard_finite_mean_curvature_unique (M : set X) (a h h' : X) :
  @is_euclidean_submanifold R n m 2 M -> M a ->
  allard_is_finite_mean_curvature M a h -> allard_is_finite_mean_curvature M a h' -> h=h'.
Proof.
move=> hM ha [hN hD] [hN' hD'].
pose d := h-h'.
have hd : Nor M a d.
  by move=> u hu; rewrite (inner_symmetric hP d u) /d (bilBr (inner_bilinear hP)) (hN u hu) (hN' u hu) subrr lexx.
have [U [G [L [hG [hDG hField]]]]] := @allard_2_5_1_finite_normal_field_value R n m M a d hM ha hd.
have h1 := hD U G L hField hDG.
have h2 := hD' U G L hField hDG.
have he : P d h = P d h' by apply: oppr_inj; rewrite -hG -h1 -h2.
have hdd : P d d=0 by rewrite {2}/d (bilBr (inner_bilinear hP)) he subrr.
by apply/eqP; rewrite -subr_eq0 -(inner_self_eq0 hP) hdd eqxx.
Qed.

Theorem allard_2_5_2_finite_mean_curvature (M : set X) (a : X)
    (b : X -> X -> X) :
  @is_euclidean_submanifold R n m 2 M -> M a ->
  @is_local_second_fundamental_form R n M a b ->
  exists h, allard_is_finite_mean_curvature M a h /\
    forall e : 'I_m -> X, orthonormal_family P e ->
      tau M a = frame_projector hP e -> h=\sum_i b (e i) (e i).
Proof.
move=> hM ha hb.
have hT := @allard_finite_tangent_projector_rank M 2%N a isT hM ha.
have [e [he hFr]] := (orthogonal_projector_frame hP bP m (tau M a)).1 hT.
have h := @allard_finite_mean_curvature_frame M a b e hM ha hb he hFr.
exists (\sum_i b (e i) (e i)); split=> // e' he' hFr'.
exact: (@allard_finite_mean_curvature_unique M a _ _ hM ha h
  (@allard_finite_mean_curvature_frame M a b e' hM ha hb he' hFr')).
Qed.
End AllardFiniteMeanCurvature.
