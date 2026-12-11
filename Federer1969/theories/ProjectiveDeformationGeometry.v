(** Federer (1969), 4.1.32, pp. 392–393:
    the printed deformation hypothesis concerns each
    genuine m-dimensional simplex E in convex A.
    Its affine cylinder image lies in an
    (m+1)-plane. Dependent tuples are handled by
    their zero current, without strengthening that
    source hypothesis.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AffineSubspaceSpace CurrentSimplexFrame PolyhedralCurrentGenerators
  InnerConvex ConvexHull ProjectiveSimplexHull
  CurrentSpaces CurrentBoundary CurrentSupportGeometry LipschitzUP FlatCurrentsUP FlatCurrentUnion
  CurrentAffineSegmentHull CurrentLipschitzAffineChainUP CurrentLipschitzAffineChainSealed
  CurrentLipschitzAffineChainSupport CurrentAffineChainFullTargetLinear
  OrientedSimplexDependentZero PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralAffinePlaneBoundary OpenSimplexGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [is_projective_deformation_plane_geometry]:
    the displayed condition spanning pp. 392–393:
    every m-dimensional simplex E contained in A
    has affine homotopy image contained in an
    (m+1)-dimensional affine plane. The tuple is
    required to be nondegenerate exactly when it
    presents such a genuine simplex.
    See Federer 4.1.32, pp. 392–393. *)
Definition is_projective_deformation_plane_geometry (R:realType) n nu
    (A:set (R_n R n)) (f g:R_n R n->R_n R nu):Prop:=
  forall m (v:'I_(m.+1)->R_n R n),
    is_nondegenerate_current_simplex v->(forall i,A (v i))->
    exists P:set (R_n R nu),
      @is_affine_subspace_dim R (R_n R nu) m.+1 P /\
      forall t x,0<=t<=1->@polyhedral_simplex_vertex_hull R n m v x->
        P ((1-t)*:f x+t*:g x).

(** Source for [projective_deformation_plane_geometry_iff_simplex_hulls]:
    Federer 4.1.32, pp. 392–393, assumes the plane condition in every
    degree j for each j-dimensional simplex E contained in A. Its
    independent edges give a nondegenerate vertex tuple. Convexity
    puts its entire hull in A as soon as all its vertices belong to A. *)
Theorem projective_deformation_plane_geometry_iff_simplex_hulls (R : realType) n nu
    (A : set (R_n R n)) (f g : R_n R n -> R_n R nu) :
  is_inner_convex A ->
  (@is_projective_deformation_plane_geometry R n nu A f g <->
    forall j (E : set (R_n R n)), E `<=` A ->
      (exists v : 'I_(j.+1) -> R_n R n,
        is_nondegenerate_current_simplex v /\ E = @polyhedral_simplex_vertex_hull R n j v) ->
      exists P : set (R_n R nu), @is_affine_subspace_dim R (R_n R nu) j.+1 P /\
        forall t x, 0 <= t <= 1 -> E x -> P ((1-t)*:f x+t*:g x)).
Proof.
move=> hConvex; split.
- move=> hVertices j E hEA [v [hNondegenerate hE]]; subst E.
  apply: (@hVertices j v hNondegenerate) => i.
  apply: (@hEA (v i)); apply: convex_hull_includes.
  by exists i.
- move=> hSimplexes j v hNondegenerate hVertices.
  pose E := @polyhedral_simplex_vertex_hull R n j v.
  have hEA : E `<=` A := @simplex_convex_hull_in_domain R n j A A v
    hConvex (fun x hx => hx) hVertices.
  apply: (@hSimplexes j E hEA); exists v; by split.
Qed.

Section ProjectiveDeformationGeometry.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n nu:nat.
Local Notation X:=(R_n R n).
Local Notation Y:=(R_n R nu).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R nu)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>@norm_full_domain_interior R Y NY y).
Variables f g:X->Y.
Hypotheses (hFLocal:@is_locally_metric_lipschitz R
    (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f)
  (hGLocal:@is_locally_metric_lipschitz R
    (real_norm_metric_space hNX) (real_norm_metric_space hNY) U g).
Local Notation Open:=(fun m v=>@open_oriented_simplex_current R h2 n m U hU v).
Local Notation Flat:=(fun m=>@is_flat_current R h2 n m U hU).
Local Notation Chain:=(fun m (T:@current_space R h2 n U hU m) hT=>
  @CurrentLipschitzAffineChain.value R h2 n nu m U Full hU hFull f g
    hFLocal hGLocal T hT (fun t x ht hx=>I)).

(** Source for [projective_deformation_degenerate]: a
    degenerate input simplex has zero actual deformation
    chain. Thus the printed plane hypothesis need
    only hold for genuine simplexes, as in
    Federer 4.1.32, pp. 392–393. *)
Theorem projective_deformation_degenerate m (v:'I_(m.+1)->X)
    (hFlat:Flat m (Open m v)):
  ~is_nondegenerate_current_simplex v->
  @is_integral_polyhedral_current R h2 nu (1+m)%N Full hFull
    (Chain m (Open m v) hFlat).
Proof.
move=>hDegenerate.
have hZero:=@open_simplex_current_dependent_zero R h2 n m U hU v hDegenerate.
pose hZeroFlat:=@flat_current_zero R h2 n m U hU.
have hInput:=@current_affine_chain_full_congruence R h2 n nu m U hU
  f g hFLocal hGLocal (Open m v) 0 hFlat hZeroFlat hZero.
rewrite hInput (@current_affine_chain_full_zero R h2 n nu m U hU
  f g hFLocal hGLocal hZeroFlat).
exact:integral_polyhedral_union_zero.
Qed.

Variable A:set X.
Hypothesis hGeometry:is_projective_deformation_plane_geometry A f g.

(** Source for [projective_deformation_from_boundary]:
    the original deformation chain is integral
    polyhedral once its boundary is, because its
    support lies in the printed plane. This is
    the application of the first proposition made
    in 4.1.32, p. 393. *)
Theorem projective_deformation_from_boundary m (v:'I_(m.+1)->X)
    (hVertices:forall i,A (v i))
    (hNondegenerate:is_nondegenerate_current_simplex v)
    (hFlat:Flat m (Open m v)):
  @is_integral_polyhedral_current R h2 nu m Full hFull
    (@current_boundary R h2 nu m Full hFull (Chain m (Open m v) hFlat))->
  @is_integral_polyhedral_current R h2 nu (1+m)%N Full hFull
    (Chain m (Open m v) hFlat).
Proof.
move=>hBoundary.
have[P [hP hImage]]:=@hGeometry m v hNondegenerate hVertices.
pose Q:=Chain m (Open m v) hFlat.
have hQFlat:=proj1 (@CurrentLipschitzAffineChain.laws R h2 n nu m U Full hU hFull
  f g hFLocal hGLocal (Open m v) hFlat (fun t x ht hx=>I)).
have hSupport:@current_support R h2 nu Full hFull (1+m)%N Q `<=` P.
  move=>y hy.
  have[t [x [ht [hx hValue]]]]:=@current_lipschitz_affine_chain_support R h2 n nu m
    U Full hU hFull f g hFLocal hGLocal (Open m v) hFlat
    (fun t x ht hx=>I) y hy.
  rewrite -hValue. exact:(@hImage t x ht
    (@open_simplex_current_hull_support R h2 n U hU m v x hx)).
exact:(@integral_polyhedral_affine_plane_boundary R h2 nu m P hP Q hQFlat
  hSupport hBoundary).
Qed.
End ProjectiveDeformationGeometry.
