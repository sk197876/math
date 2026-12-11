(** Federer (1969), 4.1.32, p. 393: the original
    cut-point cone induction for a positive-degree simplex.
    Reduce only to its actual convex vertex hull; treat the
    one-sided and degenerate cases separately. The preceding
    point-join restriction identity supplies the printed step.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerConvex HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ConvexHull SmoothCompactSet
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion CurrentRepresentableLinear
  CurrentDirac CurrentCompactElementaryPushforwards CurrentCompactBoundarySmooth
  CurrentJoinSealed OrientedSimplexCurrentSealed OrientedSimplexCurrentLaws
  OrientedSimplexNormal OrientedSimplexHullSupport OrientedSimplexDependentZero
  OrientedSimplexCutPointBoundary CurrentSimplexFrame NormalCurrentsUP
  PolyhedralCurrentGenerators PolyhedralCurrentAlgebra PolyhedralFullSimplex
  PolyhedralSimplexBoundaryFixed PolyhedralPointJoins
  PolyhedralHalfspaceGeometry HalfspaceCutConeGeometry
  HalfspaceCurrentRestriction HalfspaceCurrentRestrictionAlgebra
  HalfspaceCurrentRestrictionSupport HalfspaceCurrentRestrictionCompact
  PointJoinHalfspaceRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralHalfspaceSimplexStep.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n j:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation Index:=(smooth_compact_set hNX Full).
Variable a:Hom X R^o.
Variable c:R.
Hypothesis hInduction:forall (K:Index)
    (S:@current_space R h2 n Full hFull j),
  @integral_polyhedral_current_class R h2 n j Full hFull K S->
  forall hS:@is_integration_representable_current R h2 n j Full hFull S,
    @integral_polyhedral_current_class R h2 n j Full hFull
      (@polyhedral_halfspace_compact_index R n Full K a c)
      (@halfspace_current_restriction R h2 n j Full hFull a c S hS).
Variable K:Index.
Variable vertices:'I_(j.+2)->X.
Hypothesis hHull:@polyhedral_simplex_vertex_hull R n j.+1 vertices
  `<=` smooth_compact_carrier K.
Local Notation T:=(@OrientedSimplexCurrent.value R h2 n j.+1 vertices).
Variable hT:@is_integration_representable_current R h2 n j.+1 Full hFull T.
Local Notation Target:=(@polyhedral_halfspace_compact_index R n Full K a c).

(** Source for [integral_polyhedral_halfspace_simplex_step]: the
    positive-degree generator step of the fourth proposition,
    Federer 4.1.32, p. 393. The induction premise is solely the
    same original halfspace proposition in the preceding degree;
    it will be discharged by degree induction in the full theorem. *)
Theorem integral_polyhedral_halfspace_simplex_step:
  @integral_polyhedral_current_class R h2 n j.+1 Full hFull Target
    (@halfspace_current_restriction R h2 n j.+1 Full hFull a c T hT).
Proof.
case:(pselect (@is_nondegenerate_current_simplex R n j.+1 vertices))
  =>hIndependent.
  2:{
    have hZero:=@oriented_simplex_current_dependent_zero R h2 n j.+1
      vertices hIndependent.
    pose hZeroRep:=@represented_current_zero R h2 n j.+1 Full hFull.
    rewrite (@halfspace_restriction_congruence R h2 n j.+1 Full hFull
      a c T 0 hT hZeroRep hZero)
      (@halfspace_restriction_zero R h2 n j.+1 Full hFull a c hZeroRep).
    exact:integral_polyhedral_current_zero.
  }
pose Hull:=@polyhedral_simplex_full_hull_index R n j.+1 vertices.
pose HullA:=@polyhedral_halfspace_compact_index R n Full Hull a c.
have hHullConvex:is_inner_convex (smooth_compact_carrier Hull).
  exact:convex_hull_convex.
have hSupportHull:@current_support R h2 n Full hFull j.+1 T
    `<=` smooth_compact_carrier Hull.
  exact:oriented_simplex_current_hull_support.
have hAlternatives:=@halfspace_cut_point_or_side R X a c
  (smooth_compact_carrier Hull) hHullConvex.
case:hAlternatives=>[hInside|[hOutside|[v [hv hCut]]]].
- have hSupportSide:@current_support R h2 n Full hFull j.+1 T
      `<=` polyhedral_closed_halfspace a c.
    exact:subset_trans hSupportHull hInside.
  rewrite (@halfspace_restriction_full_support R h2 n j.+1 Full hFull
    a c T hT hSupportSide).
  have hTargetGenerator:=@integral_polyhedral_current_generator R h2 n j.+1
    Full hFull Target vertices
    (fun x hx=>conj (@hHull x hx) (@hInside x hx)).
  by rewrite polyhedral_full_simplex in hTargetGenerator.
- have hSupportOutside:forall x,@current_support R h2 n Full hFull j.+1 T x->
      ~polyhedral_closed_halfspace a c x.
    move=>x hx hBad.
    have hStrict:=@hOutside x (@hSupportHull x hx).
    by rewrite ltNge hBad in hStrict.
  rewrite (@halfspace_restriction_outside_support_zero R h2 n j.+1
    Full hFull a c T hT hSupportOutside).
  exact:integral_polyhedral_current_zero.
- pose hNormalT:=@oriented_simplex_current_normal R h2 n j.+1 vertices.
  pose B:=@current_boundary R h2 n j Full hFull T.
  pose hB:=hNormalT.1.2.
  pose hCompactB:=@current_compact_boundary_compact R h2 n j
    Full hFull T hNormalT.2.
  pose CutB:=@halfspace_current_restriction R h2 n j Full hFull a c B hB.
  pose hCutBCompact:=@halfspace_current_restriction_compact R h2 n j
    Full hFull a c B hB hCompactB.
  pose Point:=@dirac_current R h2 n Full hFull v.
  pose hPoint:=@current_compact_dirac_support R h2 n Full hFull v I.
  pose JoinB:=@CurrentJoin.value R h2 n 0%N j Point B hPoint hCompactB.
  have hBPoly:@integral_polyhedral_current_class R h2 n j Full hFull Hull B.
    exact:integral_polyhedral_simplex_boundary_fixed.
  have hCutBPoly:@integral_polyhedral_current_class R h2 n j
      Full hFull HullA CutB:=@hInduction Hull B hBPoly hB.
  have hHullAConvex:is_inner_convex (smooth_compact_carrier HullA).
    move=>x y [hx hxSide] [hy hySide] t ht0 ht1;split.
    + exact:hHullConvex x y hx hy t ht0 ht1.
    + exact:(@polyhedral_halfspace_convex R n a c x y hxSide hySide
        t ht0 ht1).
  have hvA:smooth_compact_carrier HullA v.
    split;first exact:hv.
    change (is_true (a v<=c));by rewrite hCut lexx.
  have hJoinCutPoly:=(@integral_polyhedral_point_join_fixed R h2 n j
    HullA HullA v hvA (fun x hx=>hx) hHullAConvex CutB hCutBPoly).2
      hCutBCompact.
  have hTJoin:T=JoinB:=@oriented_simplex_cut_point_boundary R h2 n j
    vertices v hIndependent hv.
  have hJoinB:@is_integration_representable_current R h2 n j.+1
      Full hFull JoinB.
    exact:(@point_join_compact_representable R h2 n j v B hB hCompactB).
  have hRestrictionEqual:=@halfspace_restriction_congruence R h2 n j.+1
    Full hFull a c T JoinB hT hJoinB hTJoin.
  have hCone:=@point_join_halfspace_restriction R h2 n j a c v hCut
    B hB hCompactB hJoinB.
  rewrite hRestrictionEqual hCone.
  have hIndex:smooth_compact_carrier HullA `<=` smooth_compact_carrier Target.
    move=>x [hx hxSide];split;first exact:@hHull x hx.
    exact:hxSide.
  exact:(@integral_polyhedral_current_monotone R h2 n j.+1 Full hFull
    HullA Target hIndex _ hJoinCutPoly).
Qed.
End PolyhedralHalfspaceSimplexStep.
