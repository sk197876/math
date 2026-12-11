(** Federer (1969), 4.1.32, p. 392: a
    projective map carries the original vertex hull
    into the hull of the vertex images. Retain
    the original convex source A and distinguish
    segment preservation from local Lipschitz regularity.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations InnerConvex ConvexHull
  ProjectiveSegmentMaps PolyhedralCurrentGenerators.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [simplex_convex_hull_in_domain]: the
    convex set A inside the original open U contains
    every vertex hull in the second proposition of
    Federer 4.1.32, p. 392. U itself need
    not be convex. *)
Theorem simplex_convex_hull_in_domain (R:realType) n m
    (A U:set (R_n R n)) (v:'I_(m.+1)->R_n R n):
  is_inner_convex A->A `<=` U->(forall i,A (v i))->
    @polyhedral_simplex_vertex_hull R n m v `<=` U.
Proof.
move=>hConvex hAU hVertices.
have hHull:@polyhedral_simplex_vertex_hull R n m v `<=` A.
  apply:convex_hull_least=>// x [i <-];exact:hVertices.
exact:subset_trans hHull hAU.
Qed.

(** Source for [projective_simplex_hull_image]: the
    exact geometric hull inclusion used to locate
    support Q in Federer 4.1.32, p. 392. *)
Theorem projective_simplex_hull_image (R:realType) n nu m
    (A:set (R_n R n)) (f:R_n R n->R_n R nu)
    (v:'I_(m.+1)->R_n R n):
  is_inner_convex A->(forall i,A (v i))->is_projective_on A f->
    f @` (@polyhedral_simplex_vertex_hull R n m v) `<=`
      @polyhedral_simplex_vertex_hull R nu m (fun i=>f (v i)).
Proof.
move=>hA hVertices hProjective.
have hVA:[set x|exists i,v i=x] `<=` A by move=>x [i <-];exact:hVertices.
have hHull:=@projective_convex_hull_image R (R_n R n) (R_n R nu)
  A [set x|exists i,v i=x] f hA hVA hProjective.
have hSets:f @` [set x|exists i,v i=x]=[set y|exists i,f (v i)=y].
  apply/seteqP;split.
  - move=>y [x [i <-] <-];by exists i.
  - move=>y [i <-];exists (v i);first by exists i.
    by [].
by rewrite /polyhedral_simplex_vertex_hull -hSets.
Qed.
