(** Federer (1969), 4.1.32, p. 393: in
    common top-dimensional coordinates an original genuine
    simplex is precisely the Euclidean current on its
    hull, with coefficient one or minus one. Use the
    preceding coefficient-one chamber normalization,
    affine vertex interpolation and determinant transport.
    No current equality is inferred from support alone.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom AffineMaps AffineMapSpaceUP RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLinearMaps ConvexHull AffineConvexHullImage
  CurrentSpaces CurrentSimplexFrame OrientedSimplexCurrentSealed
  OrientedSimplexCurrentLaws OrientedSimplexCurrentAffine
  CurrentJoinAffineSourcePushforward CurrentCompactPushforwardAlgebra
  EuclideanCharacteristicRestriction EuclideanRestrictedCompactSupport EuclideanRestrictionLaws
  EuclideanRestrictedCurrentSets EuclideanAffineRestrictedCurrent
  PolyhedralCurrentGenerators PolyhedralConvexCellDefinitions
  CompactPolyhedralAffineCoordinates SimplexAffineCoordinatesInjective
  IncreasingCubeVertices IncreasingCubeChamber IncreasingCubeSimplexCurrent
  IncreasingCubeSimplexNondegenerate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [full_simplex_euclidean_orientation]: the
    full hull of any original nondegenerate m-simplex
    in R^m is a compact finite-inequality region,
    and its actual simplex current is plus or minus
    the literal Euclidean restriction to that hull,
    supporting the common multiplicities in 4.1.32,
    p. 393. The scalar has no residual
    determinant magnitude or factorial coefficient.
    Dimension zero is retained with its actual source
    interpolation, without asserting negative point cells. *)
Theorem full_simplex_euclidean_orientation (R:realType) (h2:(1+1:R)!=0)
    m (v:'I_(m.+1)->R_n R m):
  is_nondegenerate_current_simplex v->
  exists hRegion:@is_compact_polyhedral_region R m
      (@polyhedral_simplex_vertex_hull R m m v),
    exists c:R,(c= 1 \/c= -1) /\
      @OrientedSimplexCurrent.value R h2 m m v=
        c*:(@euclidean_fundamental_restricted_current R h2 m
          (@polyhedral_simplex_vertex_hull R m m v)
          (@compact_euclidean_region_measurable R m
            (@polyhedral_simplex_vertex_hull R m m v) hRegion.1)).
Proof.
move=>hV.
pose X:=R_n R m.
pose NX:=inner_norm (@euclidean_inner_productP R m).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R m).
pose Full:set X:=fun _=>True.
pose hFull:=fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x.
have[w hW]:=@increasing_cube_vertices_exists R m.
pose hNW:=@increasing_cube_simplex_nondegenerate R m w hW.
have[A [hA hVertices]]:=@current_simplex_affine_vertices_exists R m m w v hNW.
have[L [hInjective hDescription]]:=@simplex_affine_coordinate_linear_part R m
  w v A hNW hV hA hVertices.
pose z:=A 0.
pose f:=fun x:X=>z+L x.
pose hF:=@affine_space_iso_fun_affine R X X (L,z).
have hFV:forall k,f (w k)=v k.
  move=>k;rewrite /f /z -(hDescription (w k));exact:hVertices k.
pose C:=@increasing_cube_chamber R m.
pose hC:=@increasing_cube_chamber_polyhedral R m.
pose H:=@polyhedral_simplex_vertex_hull R m m v.
have hHull:f @` C=H.
  rewrite /C /H -(@increasing_cube_chamber_hull R m w hW)
    /polyhedral_simplex_vertex_hull (@affine_convex_hull_image R X X f _ hF).
  have hImage:f @` [set x|exists k,w k=x]=[set y|exists k,v k=y].
    apply/seteqP;split.
    - move=>y [x [k <-] <-];exists k;exact:esym (hFV k).
    - move=>y [k <-];exists (w k);first by exists k.
      exact:hFV k.
  by rewrite hImage.
pose hImageRegion:=@compact_polyhedral_affine_coordinates_image R m L z C hInjective hC.
have hRegion:@is_compact_polyhedral_region R m H.
  by rewrite -hHull.
pose hCMeas:=@compact_euclidean_region_measurable R m C hC.1.
pose hImageMeas:=@compact_euclidean_region_measurable R m (f @` C) hImageRegion.1.
pose hHMeas:=@compact_euclidean_region_measurable R m H hRegion.1.
pose EC:=@euclidean_fundamental_restricted_current R h2 m C hCMeas.
pose hEC:=@compact_euclidean_restricted_current_compact R h2 m C hCMeas hC.1.
pose FW:=@OrientedSimplexCurrent.value R h2 m m w.
pose hFW:=@oriented_simplex_current_compact R h2 m m w.
have hSource:FW=EC.
  exact:(@increasing_cube_simplex_euclidean_current R h2 m w hW).
have hTransport:@current_join_affine_current R h2 m m f hF m FW hFW=
    @current_join_affine_current R h2 m m f hF m EC hEC.
  unfold current_join_affine_current.
  apply:current_compact_map_pushforward_congruence;exact:hSource.
have hTarget:=@oriented_simplex_current_affine R h2 m m f hF m w hFW.
have hTuple:(fun k=>f (w k))=v by apply:funext=>k;exact:hFV k.
rewrite hTuple in hTarget.
have hNormalized:=@euclidean_affine_restricted_current R h2 m L z hInjective
  C hCMeas hC.1 hEC hImageMeas.
have hSets:=@euclidean_restricted_current_set_congruence R h2 m
  (f @` C) H hImageMeas hHMeas hHull.
rewrite hSets in hNormalized.
pose c:=euclidean_det (hom_as_linear L)/`|euclidean_det (hom_as_linear L)|.
exists hRegion,c;split.
- apply:real_orientation_ratio_cases.
  exact:(@euclidean_det_injective R m (hom_as_linear L)).2 hInjective.
- exact:eq_trans (esym hTarget) (eq_trans hTransport hNormalized).
Qed.
