(** Federer (1969), 4.1.32, p. 393: the
    halfspace assertion is immediate in degree zero.
    The actual point current is retained on the
    closed side, including equality, and vanishes
    outside it. The target index remains K
    intersect A.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm InnerConvex HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ConvexHull CurrentSpaces CurrentDirac DiracCurrentBounds CurrentSupportGeometry
  CurrentIntegrationCriterion SmoothCompactSet HalfspaceCurrentRestriction
  HalfspaceCurrentRestrictionSupport PolyhedralHalfspaceGeometry
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralFullSimplex
  OrientedSimplexCurrentLaws OrientedSimplexHullSupport OpenSimplexGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [integral_polyhedral_halfspace_zero_simplex]:
    the printed m=0 base of the fourth
    proposition in 4.1.32, p. 393. The
    full original generator hull stays in the exact
    target K intersect A whenever its point is
    retained; no boundary-null assumption is used. *)
Theorem integral_polyhedral_halfspace_zero_simplex (R:realType)
    (h2:(1+1:R)!=0) n
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n))
      (fun _=>True))
    (a:Hom (R_n R n) R^o) (c:R) (v:'I_1->R_n R n)
    (hHull:@polyhedral_simplex_vertex_hull R n 0%N v `<=` smooth_compact_carrier K)
    (hT:@is_integration_representable_current R h2 n 0%N (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x)
      (@open_oriented_simplex_current R h2 n 0%N (fun _=>True)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x) v)):
  @integral_polyhedral_current_class R h2 n 0%N (fun _=>True)
    (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x)
    (@polyhedral_halfspace_compact_index R n (fun _=>True) K a c)
    (@halfspace_current_restriction R h2 n 0%N (fun _=>True)
      (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) a c
      (@open_oriented_simplex_current R h2 n 0%N (fun _=>True)
        (fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R (R_n R n)
          (inner_norm (@euclidean_inner_productP R n)) x) v) hT).
Proof.
pose X:=R_n R n.
pose NX:=inner_norm (@euclidean_inner_productP R n).
pose Full:set X:=fun _=>True.
pose hFull:=fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x.
pose T:=@open_oriented_simplex_current R h2 n 0%N Full hFull v.
pose L:=@polyhedral_halfspace_compact_index R n Full K a c.
case:(leP (a (v ord0)) c)=>hPointSide.
- have hHullSide:@polyhedral_simplex_vertex_hull R n 0%N v
      `<=` polyhedral_closed_halfspace a c.
    apply:convex_hull_least;last exact:polyhedral_halfspace_convex.
    move=>x [i <-];by rewrite (ord1 i).
  have hSupport:@current_support R h2 n Full hFull 0%N T
      `<=` polyhedral_closed_halfspace a c.
    exact:subset_trans (@open_simplex_current_hull_support R h2 n Full hFull
      0%N v) hHullSide.
  rewrite (@halfspace_restriction_full_support R h2 n 0%N Full hFull a c T hT hSupport).
  apply:integral_polyhedral_current_generator=>x hx;split.
  + exact:hHull x hx.
  + exact:hHullSide x hx.
- have hPoint:=@open_oriented_simplex_point R h2 n Full hFull v.
  have hOutside:forall x,@current_support R h2 n Full hFull 0%N T x->
      ~polyhedral_closed_halfspace a c x.
    move=>x hx;rewrite /T hPoint in hx.
    have hxPoint:=@dirac_current_support_subset R h2 n Full hFull (v ord0) I x hx.
    rewrite hxPoint /polyhedral_closed_halfspace.
    move=>hInside;by rewrite ltNge hInside in hPointSide.
  rewrite (@halfspace_restriction_outside_support_zero R h2 n 0%N Full hFull
    a c T hT hOutside).
  exact:integral_polyhedral_current_zero.
Qed.
