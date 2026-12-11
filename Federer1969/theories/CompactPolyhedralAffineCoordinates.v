(** Federer (1969), 4.1.32, p. 393: use
    common univalent affine coordinates for the original
    compact finite-inequality regions. Their inverse
    coordinates turn the original finite inequalities
    into another finite family. The compact image law
    and finite-dimensional inverse are already proved.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom AffineMaps AffineMapSpaceUP RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanLinearMaps EuclideanAffineSmooth
  SmoothCompactSet SmoothCompactImage PolyhedralConvexCellDefinitions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_polyhedral_affine_coordinates_image]:
    an invertible affine image of the original compact
    finite-inequality region is another literal such
    region, supporting common cells in 4.1.32,
    p. 393. Empty regions, zero covectors and
    zero-dimensional coordinate spaces are retained. *)
Theorem compact_polyhedral_affine_coordinates_image (R:realType) m
    (L:Hom (R_n R m) (R_n R m)) (z:R_n R m)
    (W:set (R_n R m)):
  injective L->is_compact_polyhedral_region W->
    is_compact_polyhedral_region ((fun x=>z+L x) @` W).
Proof.
move=>hInj [hCompact [q [a [c hSides]]]].
pose X:=R_n R m.
pose NX:=inner_norm (@euclidean_inner_productP R m).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R m).
pose Full:set X:=fun _=>True.
pose hFull:=fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x.
pose f:=fun x:X=>z+L x.
have hAffine:is_affine_map f.
  exact:(@affine_space_iso_fun_affine R X X (L,z)).
pose hSmooth:=@euclidean_affine_map_smooth R m m Full hFull f hAffine.
pose K:=@Build_smooth_compact_set R X NX hNX Full W (fun _ _=>Logic.I) hCompact.
pose Image:=@smooth_compact_image R X X NX NX hNX hNX Full Full f
  (fun _ _=>Logic.I) (norm_class_continuous (hSmooth 0%N)) K.
have[I [hLI hIL]]:=@euclidean_linear_inverse R m (hom_as_linear L) hInj.
pose J:=hom_of_linear I.
pose b i:=hom_comp (a i) J.
have hMembership y:(f @` W) y<->W (I (y-z)).
  split.
  - move=>[x hx <-];rewrite /f addrAC subrr add0r hLI;exact:hx.
  - move=>hy;exists (I (y-z));first exact:hy.
    by rewrite /f hIL addrC subrK.
split;first exact:(smooth_compact_is_compact Image).
exists q,b,(fun i=>c i+b i z).
move=>y;rewrite hMembership;split.
- move=>hy i;have h:=(hSides (I (y-z))).1 hy i.
  change (is_true (a i (I (y-z))<=c i)) in h.
  by rewrite linearB linearB lerBlDr in h.
- move=>hy;apply:(hSides (I (y-z))).2=>i.
  change (is_true (a i (I (y-z))<=c i)).
  rewrite linearB linearB lerBlDr;exact:hy i.
Qed.
