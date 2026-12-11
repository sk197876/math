(** Federer (1969), 4.1.32, p. 393: an
    invertible linear orientation change carries the original
    compact finite-inequality region to another such region.
    Here an involution suffices for the later sign change.
    Compactness is the preceding actual smooth compact-image
    law, and the original inequalities are precomposed with
    the inverse linear map.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanAffineSmooth
  SmoothCompactSet SmoothCompactImage PolyhedralConvexCellDefinitions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_polyhedral_linear_involution_image]:
    the reflected source region in the literal cell
    definition is again compact and defined by finitely
    many linear inequalities, supporting 4.1.32, p. 393.
    Empty regions, zero covectors and dimension zero
    remain; no determinant assumption is needed here. *)
Theorem compact_polyhedral_linear_involution_image (R:realType) m
    (r:Hom (R_n R m) (R_n R m)) (W:set (R_n R m)):
  cancel r r->is_compact_polyhedral_region W->
    is_compact_polyhedral_region (r @` W).
Proof.
move=>hCancel [hCompact [q [a [c hSides]]]].
pose X:=R_n R m.
pose NX:=inner_norm (@euclidean_inner_productP R m).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R m).
pose Full:set X:=fun _=>True.
pose hFull:=fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x.
pose hAffine:=@linear_affine_map R X X (hom_as_linear r).
pose hSmooth:=@euclidean_affine_map_smooth R m m Full hFull r hAffine.
pose K:=@Build_smooth_compact_set R X NX hNX Full W (fun _ _=>Logic.I) hCompact.
pose L:=@smooth_compact_image R X X NX NX hNX hNX Full Full r
  (fun _ _=>Logic.I) (norm_class_continuous (hSmooth 0%N)) K.
split;first exact:(smooth_compact_is_compact L).
exists q,(fun i=>hom_comp (a i) r),c.
move=>y;split.
- move=>[x hx <-] i;rewrite hom_compE hCancel.
  exact:(hSides x).1 hx i.
- move=>hy;exists (r y);last exact:hCancel.
  apply:(hSides (r y)).2=>i.
  exact:hy i.
Qed.
