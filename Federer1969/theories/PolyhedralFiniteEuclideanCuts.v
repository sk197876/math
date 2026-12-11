(** Federer (1969), 4.1.32, p. 393: apply the
    preceding halfspace proposition successively to an actual
    Euclidean restricted current. Every step is identified by its
    literal coordinate integral, and the resulting compact index
    is exactly the intersection of the original index with all
    defining inequalities.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentIntegrationCriterion SmoothCompactSet
  PolyhedralCurrentAlgebra PolyhedralHalfspaceGeometry PolyhedralFiniteHalfspaces
  PolyhedralHalfspaceRestriction HalfspaceCurrentRestriction
  EuclideanCharacteristicRestriction EuclideanRestrictionLaws
  EuclideanHalfspaceRestriction EuclideanLebesgueDimensions
  MeasureUP MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralFiniteEuclideanCuts.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable m:nat.
Local Notation X:=(R_n R m).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation Leb:=(@euclidean_lebesgue_measure R m).
Local Notation hLeb:=(@euclidean_lebesgue_is_measure R m).
Local Notation Index:=(smooth_compact_set hNX Full).

(** Source for [integral_polyhedral_finite_euclidean_cuts]:
    the original finite-cut inference immediately before the
    definition of oriented convex cells, Federer 4.1.32, p. 393.
    No triangulation, positive-dimensionality or nonempty-locus
    premise is added. The empty family retains the starting current. *)
Theorem integral_polyhedral_finite_euclidean_cuts q
    (a:'I_q->Hom X R^o) (c:'I_q->R)
    (B:set X) (hB:measure_measurable Leb B) (K:Index):
  @integral_polyhedral_current_class R h2 m m Full hFull K
    (@euclidean_fundamental_restricted_current R h2 m B hB)->
  @integral_polyhedral_current_class R h2 m m Full hFull
    (@polyhedral_finite_halfspace_index R m q K a c)
    (@euclidean_fundamental_restricted_current R h2 m
      (B `&` @polyhedral_finite_halfspaces R m q a c)
      (measure_measurable_intersection hLeb hB
        (@polyhedral_finite_halfspaces_measurable R m q a c))).
Proof.
elim:q a c B hB K=>[|q ih] a c B hB K hPoly.
- have hSet:(B `&` @polyhedral_finite_halfspaces R m 0%N a c)=B.
    apply/seteqP;split=>x hx;first exact:hx.1.
    split;first exact:hx.
    move=>i;exfalso;by have:=ltn_ord i;rewrite ltn0.
  have hCurrent:=@euclidean_restricted_current_set_congruence R h2 m
    (B `&` @polyhedral_finite_halfspaces R m 0%N a c) B
    (measure_measurable_intersection hLeb hB
      (@polyhedral_finite_halfspaces_measurable R m 0%N a c)) hB hSet.
  rewrite hCurrent.
  have hIndex:smooth_compact_carrier K `<=`
      smooth_compact_carrier (@polyhedral_finite_halfspace_index R m 0%N K a c).
    move=>x hx;split;first exact:hx.
    move=>i;exfalso;by have:=ltn_ord i;rewrite ltn0.
  exact:(@integral_polyhedral_current_monotone R h2 m m Full hFull
    K _ hIndex _ hPoly).
- pose firstA:=a ord0;pose firstC:=c ord0.
  pose tailA:=fun i:'I_q=>a (lift ord0 i).
  pose tailC:=fun i:'I_q=>c (lift ord0 i).
  pose First:=@polyhedral_closed_halfspace R m firstA firstC.
  pose B1:=B `&` First.
  pose hFirst:=@euclidean_halfspace_measurable R m firstA firstC.
  pose hB1:=measure_measurable_intersection hLeb hB hFirst.
  pose K1:=@polyhedral_halfspace_compact_index R m Full K firstA firstC.
  pose T:=@euclidean_fundamental_restricted_current R h2 m B hB.
  pose hT:=@euclidean_restricted_current_representable R h2 m B hB.
  have hStep:=@integral_polyhedral_halfspace_restriction R h2 m
    firstA firstC m K T hPoly hT.
  have hCut:=@euclidean_halfspace_restriction R h2 m B hB firstA firstC hT.
  rewrite hCut in hStep.
  have hTail:=ih tailA tailC B1 hB1 K1 hStep.
  have hSet:(B1 `&` @polyhedral_finite_halfspaces R m q tailA tailC)=
      (B `&` @polyhedral_finite_halfspaces R m q.+1 a c).
    apply/seteqP;split=>x hx.
    + split;first exact:hx.1.1.
      move=>i;case:(unliftP ord0 i)=>[k ->|->].
      * exact:hx.2 k.
      * exact:hx.1.2.
    + split.
      * split;first exact:hx.1.
        exact:hx.2 ord0.
      * move=>i;exact:hx.2 (lift ord0 i).
  have hCurrent:=@euclidean_restricted_current_set_congruence R h2 m
    (B1 `&` @polyhedral_finite_halfspaces R m q tailA tailC)
    (B `&` @polyhedral_finite_halfspaces R m q.+1 a c)
    (measure_measurable_intersection hLeb hB1
      (@polyhedral_finite_halfspaces_measurable R m q tailA tailC))
    (measure_measurable_intersection hLeb hB
      (@polyhedral_finite_halfspaces_measurable R m q.+1 a c)) hSet.
  rewrite hCurrent in hTail.
  have hIndex:smooth_compact_carrier
      (@polyhedral_finite_halfspace_index R m q K1 tailA tailC)
      `<=` smooth_compact_carrier
      (@polyhedral_finite_halfspace_index R m q.+1 K a c).
    move=>x [[hx hxFirst] hxTail];split;first exact:hx.
    move=>i;case:(unliftP ord0 i)=>[k ->|->].
    + exact:hxTail k.
    + exact:hxFirst.
  exact:(@integral_polyhedral_current_monotone R h2 m m Full hFull
    _ _ hIndex _ hTail).
Qed.
End PolyhedralFiniteEuclideanCuts.
