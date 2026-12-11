(** Federer (1969), 4.1.32, pp. 392–393:
    a degree-aware extension of the original uniform
    simplex-cylinder hypothesis. The printed predicate still
    quantifies over all simplex dimensions. This weaker
    auxiliary predicate needs a containing plane only
    when the deformation chain can have nonzero degree
    in the target. Higher chains vanish by the
    preceding 4.1.10, p. 364. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AffineSubspaceSpace CurrentSimplexFrame PolyhedralCurrentGenerators CurrentSpaces
  CurrentBoundary CurrentAboveDimension CurrentSupportGeometry LipschitzUP
  FlatCurrentsUP CurrentLipschitzAffineChainSealed CurrentLipschitzAffineChainSupport
  PolyhedralCurrentUnion PolyhedralAffinePlaneBoundary OpenSimplexGeometry
  ProjectiveDeformationGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [is_degree_aware_projective_deformation_plane_geometry]:
    a supporting extension of the uniform hypothesis
    in 4.1.32, pp. 392–393. Require its
    literal containing (m+1)-plane only for m+1
    at most the target dimension. The original
    printed all-dimensions predicate remains separate. *)
Definition is_degree_aware_projective_deformation_plane_geometry (R:realType) n nu
    (A:set (R_n R n)) (f g:R_n R n->R_n R nu):Prop:=
  forall m,(m<nu)%N->forall v:'I_(m.+1)->R_n R n,
    is_nondegenerate_current_simplex v->(forall i,A (v i))->
    exists P:set (R_n R nu),
      @is_affine_subspace_dim R (R_n R nu) m.+1 P /\
      forall t x,0<=t<=1->@polyhedral_simplex_vertex_hull R n m v x->
        P ((1-t)*:f x+t*:g x).

(** Source for [projective_deformation_original_degree_geometry]:
    the literal printed universal premise of 4.1.32,
    pp. 392–393, supplies the degree-aware auxiliary
    premise without an extra source or target hypothesis. *)
Theorem projective_deformation_original_degree_geometry (R:realType) n nu
    (A:set (R_n R n)) (f g:R_n R n->R_n R nu):
  @is_projective_deformation_plane_geometry R n nu A f g->
  @is_degree_aware_projective_deformation_plane_geometry R n nu A f g.
Proof.
move=>hGeometry m hWithin v hNondegenerate hVertices.
exact:(@hGeometry m v hNondegenerate hVertices).
Qed.

Section ProjectiveDeformationDegreeGeometry.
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
    hFLocal hGLocal T hT (fun t x ht hx=>Logic.I)).
Variable A:set X.
Hypothesis hGeometry:is_degree_aware_projective_deformation_plane_geometry A f g.

(** Source for [projective_deformation_degree_from_boundary]:
    the first proposition of 4.1.32, p. 392,
    gives the required polyhedral deformation from its
    polyhedral boundary in every possible target degree.
    Higher chains are the actual zero current by
    4.1.10, p. 364; no impossible affine-plane
    witness is requested for them. *)
Theorem projective_deformation_degree_from_boundary m (v:'I_(m.+1)->X)
    (hVertices:forall i,A (v i))
    (hNondegenerate:is_nondegenerate_current_simplex v)
    (hFlat:Flat m (Open m v)):
  @is_integral_polyhedral_current R h2 nu m Full hFull
    (@current_boundary R h2 nu m Full hFull (Chain m (Open m v) hFlat))->
  @is_integral_polyhedral_current R h2 nu (1+m)%N Full hFull
    (Chain m (Open m v) hFlat).
Proof.
move=>hBoundary.
pose Q:=Chain m (Open m v) hFlat.
case:(ltnP nu (1+m)%N)=>hAbove.
- change (@is_integral_polyhedral_current R h2 nu (1+m)%N Full hFull Q).
  rewrite (@current_above_dimension R h2 nu (1+m)%N hAbove Full hFull Q).
  exact:integral_polyhedral_union_zero.
- have hWithin:(m<nu)%N by move:hAbove;rewrite add1n.
have[P [hP hImage]]:=@hGeometry m hWithin v hNondegenerate hVertices.
have hQFlat:=proj1 (@CurrentLipschitzAffineChain.laws R h2 n nu m U Full hU hFull
  f g hFLocal hGLocal (Open m v) hFlat (fun t x ht hx=>Logic.I)).
have hSupport:@current_support R h2 nu Full hFull (1+m)%N Q `<=` P.
  move=>y hy.
  have[t [x [ht [hx hValue]]]]:=@current_lipschitz_affine_chain_support R h2 n nu m
    U Full hU hFull f g hFLocal hGLocal (Open m v) hFlat
    (fun t x ht hx=>Logic.I) y hy.
  rewrite -hValue. exact:(@hImage t x ht
    (@open_simplex_current_hull_support R h2 n U hU m v x hx)).
exact:(@integral_polyhedral_affine_plane_boundary R h2 nu m P hP Q hQFlat
  hSupport hBoundary).
Qed.
End ProjectiveDeformationDegreeGeometry.
