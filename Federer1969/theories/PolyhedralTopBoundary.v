(** Federer (1969), 4.1.32, p. 392: the
    n=m case of the first proposition, for both
    integral and real polyhedral boundaries. A containing
    convex compact index is supplied by the preceding
    compact convex-hull theorem.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  InnerConvex ConvexHull SmoothCompactSet EuclideanCompactConvexHullAll
  CurrentSpaces CurrentSupportGeometry CurrentBoundary
  CurrentCompactBoundarySmooth PolyhedralCurrentAlgebra PolyhedralCurrentUnion
  PolyhedralPointJoins CurrentCompactTopPointJoin.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralTopBoundary.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Variable T:@current_space R h2 n Full hFull j.+1.
Hypothesis hT:@compact (real_norm_metric_space hNX)
  (@current_support R h2 n Full hFull j.+1 T).
Hypothesis hTop:n=j.+1.
Local Notation boundary:=(@current_boundary R h2 n j Full hFull T).
Local Notation hBoundary:=(@current_compact_boundary_compact R h2 n j Full hFull T hT).

(** Source for [integral_polyhedral_top_boundary]: a
    compact positive top-degree current with integral
    polyhedral boundary is integral polyhedral, the
    reduced case in Federer 4.1.32, p. 392. *)
Theorem integral_polyhedral_top_boundary:
  @is_integral_polyhedral_current R h2 n j Full hFull boundary->
  @is_integral_polyhedral_current R h2 n j.+1 Full hFull T.
Proof.
move=>[K hK].
pose H:=convex_hull ([set (0:X)] `|` smooth_compact_carrier K).
have hCompactH:@compact (real_norm_metric_space hNX) H.
  apply:euclidean_own_norm_compact_convex_hull_all.
  exact:(@compactU (real_norm_metric_space hNX) [set (0:X)] (smooth_compact_carrier K)
    (@compact_set1 (real_norm_metric_space hNX) (0:X)) (smooth_compact_is_compact K)).
pose L:=@Build_smooth_compact_set R X NX hNX Full H (fun x _=>I) hCompactH.
have hZero:smooth_compact_carrier L (0:X).
  apply:convex_hull_includes;by left.
have hKL:smooth_compact_carrier K `<=` smooth_compact_carrier L.
  move=>x hx;apply:convex_hull_includes;by right.
have hConvex:is_inner_convex (smooth_compact_carrier L):=@convex_hull_convex R X _.
have [_ hJoin]:=@integral_polyhedral_point_join_fixed R h2 n j K L (0:X)
  hZero hKL hConvex boundary hK.
exists L;rewrite (@current_compact_top_point_join_boundary R h2 n j T hT (0:X) hTop).
exact:hJoin hBoundary.
Qed.

(** Source for [real_polyhedral_top_boundary]: the same
    original proposition for the real polyhedral class,
    required by the final paragraph of 4.1.32,
    p. 393. No integrality premise remains. *)
Theorem real_polyhedral_top_boundary:
  @is_polyhedral_current R h2 n j Full hFull boundary->
  @is_polyhedral_current R h2 n j.+1 Full hFull T.
Proof.
move=>[K hK].
pose H:=convex_hull ([set (0:X)] `|` smooth_compact_carrier K).
have hCompactH:@compact (real_norm_metric_space hNX) H.
  apply:euclidean_own_norm_compact_convex_hull_all.
  exact:(@compactU (real_norm_metric_space hNX) [set (0:X)] (smooth_compact_carrier K)
    (@compact_set1 (real_norm_metric_space hNX) (0:X)) (smooth_compact_is_compact K)).
pose L:=@Build_smooth_compact_set R X NX hNX Full H (fun x _=>I) hCompactH.
have hZero:smooth_compact_carrier L (0:X).
  apply:convex_hull_includes;by left.
have hKL:smooth_compact_carrier K `<=` smooth_compact_carrier L.
  move=>x hx;apply:convex_hull_includes;by right.
have hConvex:is_inner_convex (smooth_compact_carrier L):=@convex_hull_convex R X _.
have [_ hJoin]:=@real_polyhedral_point_join_fixed R h2 n j K L (0:X)
  hZero hKL hConvex boundary hK.
exists L;rewrite (@current_compact_top_point_join_boundary R h2 n j T hT (0:X) hTop).
exact:hJoin hBoundary.
Qed.
End PolyhedralTopBoundary.
