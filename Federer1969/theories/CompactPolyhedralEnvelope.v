(** Federer (1969), 4.1.32, p. 393: put
    all original finite simplex regions in one
    compact coordinate rectangle before common cuts.
    Reuse the already proved compact coordinate bound
    and the literal closed rectangle from the
    preceding fifth proposition. No nonempty source
    point or new compactness theorem is required.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanScalarCoordinateMaps SmoothCompactSet OrientedRectangleDomain ScalarSegmentFactors
  PolyhedralConvexCellDefinitions CompactPolyhedralFiniteIndex
  PolyhedralRectangleCompactIndex CompactEuclideanEnclosingRectangle.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [scalar_rectangle_closed_polyhedral_region]:
    the preceding literal closed rectangle has a
    finite linear-inequality presentation, supporting the
    common base region of 4.1.32, p. 393.
    Endpoint order is arbitrary; reversed sides
    give an empty region and the empty product
    remains the positive zero-dimensional point. *)
Theorem scalar_rectangle_closed_polyhedral_region (R:realType) (f:seq (R*R)):
  @is_compact_polyhedral_region R
    (oriented_rectangle_dimension (@scalar_segment_factors R f))
    (@scalar_rectangle_closed_carrier R f).
Proof.
pose n:=oriented_rectangle_dimension (@scalar_segment_factors R f).
pose X:=R_n R n.
pose I:finType:=[the finType of ('I_n*bool)%type].
pose a (i:I):Hom X R^o:=if i.2 then @euclidean_scalar_coordinate_map R n i.1
  else -(@euclidean_scalar_coordinate_map R n i.1).
pose c (i:I):R:=if i.2 then (nth (0,0) f (val i.1)).2
  else -(nth (0,0) f (val i.1)).1.
apply:(@compact_polyhedral_region_finite_index R n I
  (@scalar_rectangle_closed_carrier R f) a c (@scalar_rectangle_closed_compact R f)).
move=>x;split.
- move=>hx [i b];case:b.
  + exact:(andP (hx i)).2.
  + change (is_true (-x i<= -(nth (0,0) f (val i)).1)).
    by rewrite lerN2;exact:(andP (hx i)).1.
- move=>hSides i;apply/andP;split.
  + have h:=hSides (i,false).
    change (is_true (-x i<= -(nth (0,0) f (val i)).1)) in h.
    by rewrite lerN2 in h.
  + exact:hSides (i,true).
Qed.

(** Source for [compact_polyhedral_region_envelope]: every
    original compact index is contained in a compact
    finite-inequality coordinate rectangle, supporting the
    last proposition of 4.1.32, p. 393.
    Empty compact sets and zero ambient dimension
    retain the same existence statement without a
    selected original source point. *)
Theorem compact_polyhedral_region_envelope (R:realType) n
    (K:set (R_n R n)):
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R n))) K->
  exists (B:set (R_n R n)) (hB:@is_compact_polyhedral_region R n B),K `<=` B.
Proof.
move=>hCompact.
have[r [hr hBound]]:=@compact_euclidean_strict_coordinate_bound R n K hCompact.
have[f [hDimension [_ hEndpoints]]]:=@scalar_enclosing_rectangle_parameters R n r hr.
subst n.
exists (@scalar_rectangle_closed_carrier R f),(@scalar_rectangle_closed_polyhedral_region R f).
move=>x hx i.
rewrite hEndpoints /=.
have[hLower hUpper]:=andP (hBound x hx i).
apply/andP;split;exact:ltW.
Qed.
