(** Federer (1969), 4.1.32, pp. 392–393: a genuine
    m-simplex lies in its m-dimensional affine span. The actual
    independent edge family is a basis of its own span; no
    ambient plane of an impossible dimension is selected.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import ModuleQuotient
  Hom SubspaceCarrier LinearBasis FiniteCoordinates
  FiniteSpans FiniteSpanSpace GrassmannSubspaces GrassmannAbbreviations
  EuclideanInnerProduct AffineMaps AffineSubspaceSpace InnerConvex ConvexHull
  CurrentSimplexFrame PolyhedralCurrentGenerators.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nondegenerate_simplex_plane_exists]: the genuine
    m-dimensional simplex in the projective deformation and halfspace
    arguments of Federer 4.1.32, pp. 392–393. The full vertex hull,
    rather than only the current support, is contained in the plane. *)
Theorem nondegenerate_simplex_plane_exists (R:realType) n m
    (v:'I_(m.+1)->R_n R n):
  @is_nondegenerate_current_simplex R n m v->
  exists A:set (R_n R n),
    @is_affine_subspace_dim R (R_n R n) m A /\
    @polyhedral_simplex_vertex_hull R n m v `<=` A.
Proof.
move=>hIndependent.
pose X:=R_n R n.
pose edge:=@current_simplex_edge_family R n m v.
pose W:=@finite_span_subspace R X m edge.
have hBasis:@is_basis R (Choice.clone 'I_m _) (subspace_space W)
    (@finite_span_basis R X m edge).
  exact:(@finite_span_basisP R X m edge hIndependent).
pose GW:@G R X m:=@GrassmannSubspace R X m W
  (ex_intro _ (@finite_span_basis R X m edge) hBasis).
pose A:=@affine_coset R X m (v ord0) GW.
have hVertices:forall k,A (v k).
  move=>k;case:(unliftP ord0 k)=>[i ->|->].
  - exact:(@finite_span_generator R X m edge i).
  - exact:(@affine_coset_base R X m (v ord0) GW).
have hConvex:is_inner_convex A.
  move=>x y hx hy t ht0 ht1.
  apply:(@affine_coset_is_affine_subspace R X m (v ord0) GW
    x y (1-t) t hx hy).
  exact:subrK.
exists A;split.
- by exists (v ord0),GW.
- apply:convex_hull_least=>// x [k <-];exact:hVertices.
Qed.
