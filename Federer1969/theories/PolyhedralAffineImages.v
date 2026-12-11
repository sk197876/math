(** Federer (1969), 4.1.32, p. 392: affine
    coordinate changes in the first proposition preserve
    integral polyhedral chains and their real span.
    Reuse the fixed-index affine image laws of
    4.1.23, pp. 379–380, and the original
    normality and support laws of 4.1.22, p. 379.
    No generation proof is repeated here. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom ModuleQuotient TopologicalGroupUP
  AffineMaps RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormClassOneUP NormRegularity InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAffineSmooth ConvexHull
  SmoothCompactSet SmoothCompactImage EuclideanCompactConvexHullAll CurrentSpaces
  CurrentSupportGeometry CurrentCompactSmoothAlgebra CurrentCompactCurrentArithmetic
  CurrentCompactPushforwardAlgebra CurrentPushforwardDataIndependence
  CurrentJoinAffineSourcePushforward OrientedSimplexCurrentSealed
  OrientedSimplexCurrentLaws OrientedSimplexCurrentAffine
  GeneratedAdditiveSubgroupUP GeneratedLinearSubspaceUP
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralFullSimplex PolyhedralNormal PolyhedralAffinePushforward.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralAffineImages.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation FullX:=(fun _:X=>True).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hFullX:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation hFullY:=(fun (y:Y) (_:True)=>@norm_full_domain_interior R Y NY y).
Local Notation CX:=(@current_space R h2 n FullX hFullX m).
Local Notation CY:=(@current_space R h2 nu FullY hFullY m).
Local Notation Compact:=(fun T:CX=>@compact (real_norm_metric_space hNX)
  (@current_support R h2 n FullX hFullX m T)).
Variable f:X->Y.
Hypothesis hAffine:is_affine_map f.
Local Notation hImage:=(fun (x:X) (_:True)=>I).
Local Notation hSmooth:=(@euclidean_affine_map_smooth R n nu FullX hFullX f hAffine).
Local Notation Push:=(fun (T:CX) (hT:Compact T)=>
  @current_compact_map_pushforward R h2 n nu FullX FullY hFullX hFullY
    f hImage hSmooth m T hT).

(** Source for [polyhedral_affine_simplex]: the preceding
    exact affine simplex image in 4.1.11, p. 366,
    used for the affine coordinate changes in 4.1.32,
    p. 392. Singular maps and degenerate vertices remain
    allowed; the compactness witness is arbitrary. *)
Lemma polyhedral_affine_simplex (v:'I_(m.+1)->X)
    (hT:Compact (@OrientedSimplexCurrent.value R h2 n m v)):
  Push (@OrientedSimplexCurrent.value R h2 n m v) hT=
    @OrientedSimplexCurrent.value R h2 nu m (fun i=>f (v i)).
Proof.
apply:(eq_trans _ (@oriented_simplex_current_affine R h2 n nu f hAffine m v hT)).
exact:current_pushforward_data_independent.
Qed.

Variables (K:smooth_compact_set hNX FullX) (L:smooth_compact_set hNY FullY).
Hypothesis hImageIndex:forall x,smooth_compact_carrier K x->smooth_compact_carrier L (f x).
Local Notation IntegralSource:=(@integral_polyhedral_current_class R h2 n m FullX hFullX K).
Local Notation IntegralTarget:=(@integral_polyhedral_current_class R h2 nu m FullY hFullY L).
Local Notation RealSource:=(@polyhedral_current_subspace R h2 n m FullX hFullX K).
Local Notation RealTarget:=(@polyhedral_current_subspace R h2 nu m FullY hFullY L).

(** Source for [affine_generator]: an admissible original
    simplex maps to its vertex-image simplex by
    4.1.11, p. 366, with full target hull
    in the convex compact index, supporting the
    coordinate changes in 4.1.32, p. 392. *)
Local Lemma affine_generator (T:CX):
  @polyhedral_simplex_generators R h2 n m FullX hFullX K T->
  Compact T /\forall hT:Compact T,IntegralTarget (Push T hT).
Proof.
move=>[v [hHull hValue]].
have hPoly:=@integral_polyhedral_current_generator R h2 n m FullX hFullX K v hHull.
rewrite hValue in hPoly.
have hCompact:=(@integral_polyhedral_current_normal_support R h2 n m
  FullX hFullX K T hPoly).1.2.
split;first exact:hCompact.
move=>hT.
exact:(@integral_polyhedral_current_affine_pushforward R h2 n nu m
  FullX FullY hFullX hFullY f hAffine hImage K L hImageIndex T hPoly hT).
Qed.

(** Source for [integral_polyhedral_affine_fixed]: affine
    images preserve the original integral subgroup in
    every containing convex compact target index,
    supporting Federer 4.1.32, p. 392. *)
Theorem integral_polyhedral_affine_fixed
    (hConvex:is_inner_convex (smooth_compact_carrier L)) (T:CX):
  IntegralSource T->Compact T /\forall hT:Compact T,IntegralTarget (Push T hT).
Proof.
move=>hPoly.
have hCompact:=(@integral_polyhedral_current_normal_support R h2 n m
  FullX hFullX K T hPoly).1.2.
split;first exact:hCompact.
move=>hT.
exact:(@integral_polyhedral_current_affine_pushforward R h2 n nu m
  FullX FullY hFullX hFullY f hAffine hImage K L hImageIndex T hPoly hT).
Qed.

(** Source for [real_polyhedral_affine_fixed]: the real
    span counterpart of affine preservation, required by
    the last paragraph of Federer 4.1.32, p. 393.
    There is no integrality or sign restriction on a
    real coefficient. *)
Theorem real_polyhedral_affine_fixed
    (hConvex:is_inner_convex (smooth_compact_carrier L)) (T:CX):
  RealSource T->Compact T /\forall hT:Compact T,RealTarget (Push T hT).
Proof.
move=>hPoly.
have hCompact:=(@real_polyhedral_current_normal_support R h2 n m
  FullX hFullX K T hPoly).1.2.
split;first exact:hCompact.
move=>hT.
exact:(@real_polyhedral_current_affine_pushforward R h2 n nu m
  FullX FullY hFullX hFullY f hAffine hImage K L hImageIndex T hPoly hT).
Qed.
End PolyhedralAffineImages.

Section PolyhedralAffineUnion.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu m:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation FullX:=(fun _:X=>True).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hFullX:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation hFullY:=(fun (y:Y) (_:True)=>@norm_full_domain_interior R Y NY y).
Variable f:X->Y.
Hypothesis hAffine:is_affine_map f.
Local Notation hImage:=(fun (x:X) (_:True)=>I).
Local Notation hSmooth:=(@euclidean_affine_map_smooth R n nu FullX hFullX f hAffine).
Variable T:@current_space R h2 n FullX hFullX m.
Hypothesis hT:@compact (real_norm_metric_space hNX)
  (@current_support R h2 n FullX hFullX m T).
Local Notation Image:=(@current_compact_map_pushforward R h2 n nu FullX FullY
  hFullX hFullY f hImage hSmooth m T hT).

(** Source for [affine_polyhedral_containing_index]: the
    compact convex hull of the original affine
    image f(K) supplies one index, by the
    preceding compact-hull result used for 4.1.32,
    p. 392. Empty K is allowed. *)
Local Definition affine_polyhedral_containing_index (K:smooth_compact_set hNX FullX):
    smooth_compact_set hNY FullY.
Proof.
pose FK:=@smooth_compact_image R X Y NX NY hNX hNY FullX FullY f hImage
  (norm_class_continuous (hSmooth 0%N)) K.
refine (@Build_smooth_compact_set R Y NY hNY FullY
  (convex_hull (smooth_compact_carrier FK)) (fun y _=>I) _).
exact:euclidean_own_norm_compact_convex_hull_all (smooth_compact_is_compact FK).
Defined.

(** Source for [integral_polyhedral_affine_union]: the
    original affine coordinate changes preserve the full
    integral compact union, used in Federer 4.1.32,
    p. 392. The containing convex compact index is
    proved to exist and is hidden inside this proof. *)
Theorem integral_polyhedral_affine_union:
  @is_integral_polyhedral_current R h2 n m FullX hFullX T->
  @is_integral_polyhedral_current R h2 nu m FullY hFullY Image.
Proof.
move=>[K hK];pose L:=affine_polyhedral_containing_index K.
have hImageIndex:forall x,smooth_compact_carrier K x->smooth_compact_carrier L (f x).
  move=>x hx;apply:convex_hull_includes;by exists x.
have hConvex:is_inner_convex (smooth_compact_carrier L):=@convex_hull_convex R Y _.
have [_ hResult]:=@integral_polyhedral_affine_fixed R h2 n nu m f hAffine
  K L hImageIndex hConvex T hK.
exists L;exact:hResult hT.
Qed.

(** Source for [real_polyhedral_affine_union]: the real
    polyhedral compact union is preserved by the same
    arbitrary affine map, required by Federer 4.1.32,
    p. 393, final paragraph. *)
Theorem real_polyhedral_affine_union:
  @is_polyhedral_current R h2 n m FullX hFullX T->
  @is_polyhedral_current R h2 nu m FullY hFullY Image.
Proof.
move=>[K hK];pose L:=affine_polyhedral_containing_index K.
have hImageIndex:forall x,smooth_compact_carrier K x->smooth_compact_carrier L (f x).
  move=>x hx;apply:convex_hull_includes;by exists x.
have hConvex:is_inner_convex (smooth_compact_carrier L):=@convex_hull_convex R Y _.
have [_ hResult]:=@real_polyhedral_affine_fixed R h2 n nu m f hAffine
  K L hImageIndex hConvex T hK.
exists L;exact:hResult hT.
Qed.
End PolyhedralAffineUnion.
