(** Federer (1969), 4.1.32, p. 392: the
    hull of m+1 vertices lies in an affine
    subspace of dimension at most m. Reuse the
    exact-dimensional span of a genuine simplex
    and the earlier lower-dimensional containment for a
    dependent simplex.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations AffineSubspaceSpace
  CurrentSimplexFrame PolyhedralCurrentGenerators DegenerateSimplexPlane
  NondegenerateSimplexPlane.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [simplex_hull_affine_plane_exists]: the
    original target vertex hull in the projective-image
    proof lies in a plane of dimension at most
    the current degree, Federer 4.1.32, p. 392.
    The empty edge family and dependent vertices are
    retained; no impossible ambient plane is assumed. *)
Theorem simplex_hull_affine_plane_exists (R:realType) n m
    (v:'I_(m.+1)->R_n R n):
  exists d (A:set (R_n R n)),(d<=m)%N /\
    @is_affine_subspace_dim R (R_n R n) d A /\
    @polyhedral_simplex_vertex_hull R n m v `<=` A.
Proof.
case:(pselect (is_nondegenerate_current_simplex v))=>h.
- have[A [hA hHull]]:=@nondegenerate_simplex_plane_exists R n m v h.
  exists m,A;split;first exact:leqnn.
  by split.
- have[d [A [hd [hA hHull]]]]:=@degenerate_simplex_plane_exists R n m v h.
  exists d,A;split;first exact:ltnW hd.
  by split.
Qed.
