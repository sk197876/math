(** Federer (1969), 4.1.32, p. 393: common
    coordinates of a genuine full-dimensional simplex
    are univalent. The old affine interpolation sends
    its edge basis to the target edge basis; apply
    the preceding basis-map theorem of 1.4.4, p. 19.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom AffineMaps LinearBasis FiniteCoordinates BasisMap
  GrassmannAbbreviations EuclideanInnerProduct CurrentSimplexFrame.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [simplex_affine_coordinate_linear_part]:
    an affine map between two original genuine
    m-simplexes in R^m has an injective linear part,
    supporting common-coordinate multiplicities in 4.1.32,
    p. 393. Its affine decomposition is retained
    exactly; no canonical inverse or frame is exposed. *)
Theorem simplex_affine_coordinate_linear_part (R:realType) m
    (w v:'I_(m.+1)->R_n R m) (A:R_n R m->R_n R m):
  is_nondegenerate_current_simplex w->is_nondegenerate_current_simplex v->
  is_affine_map A->(forall k,A (w k)=v k)->
  exists L:Hom (R_n R m) (R_n R m),
    injective L /\forall x,A x=A 0+L x.
Proof.
move=>hW hV hA hVertices.
pose X:=R_n R m.
pose L:=@HomMap R X X (affine_linear_part A)
  (introT (asboolP _) (@affine_linear_part_linear R X X A hA)).
have hEdges:forall i,L (@current_simplex_edge_family R m m w i)=
    @current_simplex_edge_family R m m v i.
  move=>i;rewrite /current_simplex_edge_family linearB.
  change ((A (w (lift ord0 i))-A 0)-(A (w ord0)-A 0)=
    v (lift ord0 i)-v ord0).
  by rewrite !hVertices opprB addrA subrK.
have hImageBasis:is_basis (fun i=>hom_as_linear L
    (@current_simplex_edge_family R m m w i)).
  have hEqual:(fun i=>hom_as_linear L (@current_simplex_edge_family R m m w i))=
      @current_simplex_edge_family R m m v.
    apply:funext=>i;exact:hEdges i.
  rewrite hEqual;exact:current_simplex_nondegenerate_basis hV.
exists L;split.
- exact:(@basis_map_injective R [the choiceType of 'I_m] X X
    (@current_simplex_edge_family R m m w)
    (@current_simplex_nondegenerate_basis R m w hW) (hom_as_linear L) hImageBasis).
- move=>x;exact:affine_decomposition A x.
Qed.
