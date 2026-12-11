(** Federer (1969), 4.1.32, p. 393: the
    actual restriction of one unit-oriented region to
    a common closed sign region is either that
    whole common region current or zero. A failed
    defining side leaves only a lower plane, and
    the earlier flat support theorem makes its
    top-degree current vanish.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finfun classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentIntegrationCriterion
  CompactCurrentSetRestriction EuclideanLebesgueDimensions
  EuclideanCharacteristicRestriction EuclideanRestrictionLaws
  EuclideanRestrictedCompactSupport EuclideanRestrictedCurrentSets
  PolyhedralConvexCellDefinitions PolyhedralFiniteArrangement
  PolyhedralArrangementInclusion NonzeroCovectorAffinePlane
  EuclideanPolyhedralRegionLaws MeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EuclideanPolyhedralArrangementPiece.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables j q:nat.
Local Notation n:=j.+1.
Local Notation X:=(R_n R n).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X
  (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Variables K W:set X.
Hypothesis hK:@is_compact_polyhedral_region R n K.
Hypothesis hW:@is_compact_polyhedral_region R n W.
Variable a:'I_q->Hom X R^o.
Variable c:'I_q->R.
Hypothesis hEffective:forall k,a k!=0.
Variable P:pred 'I_q.
Hypothesis hDescription:forall x,W x<->forall k,P k->a k x<=c k.
Variable sign:{ffun 'I_q->bool}.
Local Notation A:=(@polyhedral_arrangement_region R n q K a c sign).
Local Notation hA:=(@polyhedral_arrangement_region_polyhedral R n q K a c sign hK).
Local Notation hAMeas:=(@compact_euclidean_region_measurable R n A hA.1).
Hypothesis hWMeas:measure_measurable Leb W.
Local Notation EW:=(@euclidean_fundamental_restricted_current R h2 n W hWMeas).
Hypothesis hEW:@is_integration_representable_current R h2 n n Full hFull EW.

(** Source for [euclidean_polyhedral_arrangement_piece]:
    one original coordinate-oriented region contributes
    exactly coefficient one or zero on a common
    closed region, supporting the final multiplicity
    construction in 4.1.32, p. 393. The
    intersection and both measurable/representation
    witnesses are literal. Empty regions are included;
    effectiveness of the common cuts supplies their
    proved codimension-one dimension. *)
Theorem euclidean_polyhedral_arrangement_piece:
  @current_compact_set_restriction R h2 n n Full hFull A hA.1 EW hEW=
    if pselect (A `<=` W) then
      @euclidean_fundamental_restricted_current R h2 n A hAMeas else 0.
Proof.
pose hIntersection:=@compact_polyhedral_region_intersection R n W A hW hA.
pose hIntersectionMeas:=@compact_euclidean_region_measurable R n (W `&` A) hIntersection.1.
have hCut:=@euclidean_compact_region_current_intersection R h2 n W A
  hWMeas hA.1 hIntersectionMeas hEW.
rewrite hCut;case:(pselect (A `<=` W))=>hContained.
- have hSet:W `&` A=A.
    apply/seteqP;split;first by move=>x [_ hx].
    move=>x hx;split;[exact:hContained x hx|exact:hx].
  exact:(@euclidean_restricted_current_set_congruence R h2 n
    (W `&` A) A hIntersectionMeas hAMeas hSet).
- have hAlternative:=@polyhedral_arrangement_region_inclusion R n q
    K W a c P sign hDescription.
  case:hAlternative=>[hIncludes|[k hPlaneSupport]].
  + exfalso;exact:hContained hIncludes.
  + pose Q:set X:=[set x|a k x=c k].
    have hPlane:=@nonzero_covector_successor_affine_plane R j (a k) (c k) (hEffective k).
    apply:(@euclidean_polyhedral_region_lower_plane_zero R h2 n j (ltnSn j)
      (W `&` A) Q hIntersection hIntersectionMeas hPlane).
    move=>x [hWx hAx];exact:hPlaneSupport x (conj hAx hWx).
Qed.
End EuclideanPolyhedralArrangementPiece.
