(** Federer (1969), 4.1.32, p. 393: every
    original ordered simplex is a literal oriented convex
    cell. One genuine increasing-cube simplex was identified
    with its actual restricted Euclidean current using the
    preceding prism formula. The original arbitrary-source
    affine parametrisation of 4.1.11, p. 366, then
    gives the exact target current, including degeneracies.
    No matching-support identification is substituted.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentSupportGeometry
  OrientedSimplexCurrentSealed OrientedSimplexCurrentLaws OrientedSimplexCurrentParametrisation
  CurrentJoinAffineSourcePushforward CurrentCompactPushforwardAlgebra
  EuclideanRestrictedCompactSupport PolyhedralConvexCellDefinitions
  IncreasingCubeVertices IncreasingCubeChamber IncreasingCubeSimplexCurrent
  IncreasingCubeSimplexNondegenerate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [oriented_simplex_convex_cell]: the original
    ordered m-simplex is an affine image of E^m
    restricted to a compact finite-inequality region, exactly
    the oriented convex cell definition of 4.1.32,
    p. 393. Every ambient dimension, singular target
    simplex and the actual positive E^0 point remain. *)
Theorem oriented_simplex_convex_cell (R:realType) (h2:(1+1:R)!=0)
    n m (v:'I_(m.+1)->R_n R n):
  @is_oriented_convex_cell R h2 n m (@OrientedSimplexCurrent.value R h2 n m v).
Proof.
have[w hW]:=@increasing_cube_vertices_exists R m.
have hNondegenerate:=@increasing_cube_simplex_nondegenerate R m w hW.
have[A [hA hParam]]:=@oriented_simplex_current_parametrisation R h2 m n w v hNondegenerate.
pose W:=@increasing_cube_chamber R m.
pose hRegion:=@increasing_cube_chamber_polyhedral R m.
have hSource:=@increasing_cube_simplex_euclidean_current R h2 m w hW.
have hImage:
    @current_join_affine_current R h2 m n A hA m
      (@OrientedSimplexCurrent.value R h2 m m w)
      (@oriented_simplex_current_compact R h2 m m w)=
    @polyhedral_oriented_cell_image R h2 n m W hRegion.1 A hA.
  rewrite /polyhedral_oriented_cell_image /current_join_affine_current.
  apply:current_compact_map_pushforward_congruence.
  exact:hSource.
exists W,hRegion,A,hA.
exact:eq_trans (esym hParam) hImage.
Qed.
