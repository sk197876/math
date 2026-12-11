(** Federer (1969), 4.1.32, p. 393: the
    enclosing rectangular current is integral polyhedral.
    Reuse its exact factorial simplex decomposition
    from 4.1.11, p. 366, and the original
    Euclidean restriction identity of 4.1.8,
    p. 362. The empty rectangle is E^0.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerConvex HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ConvexHull CurrentSpaces SmoothCompactSet OrientedRectangleDomain ScalarSegmentFactors
  ScalarRectangleBox ScalarRectangleBoxMeasurable ScalarRectangleBoxCurrent
  EuclideanCharacteristicRestriction CurrentScalarRectangle CurrentScalarRectangleVertex
  CurrentScalarRectangleDecomposition CurrentDomainTransport CurrentEqualDomainRestriction
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralFiniteFamilies PolyhedralSimplexUnion PolyhedralFullSimplex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralScalarRectangles.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Local Notation D:=(fun f=>oriented_rectangle_dimension (@scalar_segment_factors R f)).
Local Notation Full:=(fun d=>fun _:R_n R d=>True).
Local Notation hFull:=(fun d (x:R_n R d) (_:True)=>@norm_full_domain_interior R
  (R_n R d) (inner_norm (@euclidean_inner_productP R d)) x).

(** Source for [integral_polyhedral_scalar_rectangle_union]:
    the actual original rectangular current is integral
    polyhedral, supporting the compact finite-inequality
    assertion in 4.1.32, p. 393. All
    original endpoint orders and dimension zero remain. *)
Theorem integral_polyhedral_scalar_rectangle_union (f:seq (R*R)):
  @is_integral_polyhedral_current R h2 (D f) (D f) (Full (D f)) (hFull (D f))
    (@current_scalar_rectangle R h2 f).
Proof.
have[I [v [hCard [hValue hVertices]]]]:=@current_scalar_rectangle_decomposition R h2 f.
rewrite hValue;apply:integral_polyhedral_union_finite_family=>i.
exact:integral_polyhedral_simplex_union.
Qed.

(** Source for [integral_polyhedral_scalar_rectangle_fixed]:
    if a convex compact K contains every original
    rectangle corner, its literal rectangular current
    belongs to the integral fixed-K group. This
    retains the exact starting index for the cuts
    in Federer 4.1.32, p. 393. *)
Theorem integral_polyhedral_scalar_rectangle_fixed (f:seq (R*R))
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R (D f))) (Full (D f)))
    (hConvex:is_inner_convex (smooth_compact_carrier K))
    (hCorners:forall x,@is_current_scalar_rectangle_vertex R f x->smooth_compact_carrier K x):
  @integral_polyhedral_current_class R h2 (D f) (D f) (Full (D f)) (hFull (D f)) K
    (@current_scalar_rectangle R h2 f).
Proof.
have[I [v [hCard [hValue hVertices]]]]:=@current_scalar_rectangle_decomposition R h2 f.
rewrite hValue;apply:integral_polyhedral_fixed_finite_family=>i.
have hHull:@polyhedral_simplex_vertex_hull R (D f) (D f) (v i)
    `<=` smooth_compact_carrier K.
  apply:convex_hull_least=>// x [j <-];exact:hCorners _ (hVertices i j).
have hSimplex:=@integral_polyhedral_current_generator R h2 (D f) (D f)
  (Full (D f)) (hFull (D f)) K (v i) hHull.
by rewrite polyhedral_full_simplex in hSimplex.
Qed.

(** Source for [scalar_rectangle_full_euclidean_restriction]:
    the old full-source rectangular current is the
    actual E^m restricted to its open coordinate box,
    the starting current of the cut proof in
    4.1.32, p. 393. Only equal-domain presentations
    are identified; the original E^0 is retained. *)
Theorem scalar_rectangle_full_euclidean_restriction (f:seq (R*R)):
  scalar_rectangle_ordered f->
  @current_scalar_rectangle R h2 f=
    @euclidean_fundamental_restricted_current R h2 (D f)
      (@scalar_rectangle_box R f) (@scalar_rectangle_box_measurable R f).
Proof.
move=>hOrdered;rewrite /current_scalar_rectangle.
rewrite (@current_equal_domain_restriction R h2 (D f) (D f)
  (@oriented_rectangle_domain R (@scalar_segment_factors R f)) (Full (D f))
  (@oriented_rectangle_domain_open R (@scalar_segment_factors R f)) (hFull (D f))
  (@current_scalar_rectangle_domain R f)
  (fun x hx=>@scalar_rectangle_domain_whole R f x)).
exact:scalar_rectangle_euclidean_restriction hOrdered.
Qed.

(** Source for [integral_polyhedral_euclidean_rectangle]:
    the actual Euclidean current restricted to the
    original ordered coordinate box is integral
    polyhedral, supporting the fifth proposition in
    4.1.32, p. 393. *)
Theorem integral_polyhedral_euclidean_rectangle (f:seq (R*R))
    (hOrdered:scalar_rectangle_ordered f):
  @is_integral_polyhedral_current R h2 (D f) (D f) (Full (D f)) (hFull (D f))
    (@euclidean_fundamental_restricted_current R h2 (D f)
      (@scalar_rectangle_box R f) (@scalar_rectangle_box_measurable R f)).
Proof.
rewrite -(scalar_rectangle_full_euclidean_restriction hOrdered).
exact:integral_polyhedral_scalar_rectangle_union.
Qed.
End PolyhedralScalarRectangles.
