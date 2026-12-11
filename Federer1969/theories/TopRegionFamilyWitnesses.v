(** Federer (1969), 4.1.32, p. 393: collect
    the original signed-unit region witnesses for a
    finite family. Each region remains nonempty and
    inside the original compact index, and the
    actual current has its exact unit sign. The
    selections are local to this existence proof;
    no chosen witness is exposed as a new
    mathematical operation.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import CurrentDensityUP
  Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces EuclideanCharacteristicRestriction
  EuclideanRestrictedCompactSupport PolyhedralConvexCellDefinitions TopPolyhedralRegionExpressions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [top_signed_unit_family_witnesses]: a
    finite original signed-unit family has simultaneous
    region and coefficient witnesses, supporting common
    cells in 4.1.32, p. 393. The finite
    family may be empty. All current equalities are
    exact, rather than almost-everywhere statements
    about their chosen representatives. *)
Theorem top_signed_unit_family_witnesses (R:realType) (h2:(1+1:R)!=0) j
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R j.+1))
      (fun _=>True)) (I:finType)
    (S:I->@full_current_space R h2 j.+1 j.+1):
  (forall i,@is_top_polyhedral_signed_unit R h2 j K (S i))->
  exists (W:I->set (R_n R j.+1))
    (hRegion:forall i,@is_compact_polyhedral_region R j.+1 (W i)) (e:I->R),
    (forall i,exists x,W i x) /\
    (forall i,W i `<=` smooth_compact_carrier K) /\
    (forall i,e i= 1 \/e i= -1) /\
    forall i,S i=e i*:(@euclidean_fundamental_restricted_current R h2 j.+1 (W i)
      (@compact_euclidean_region_measurable R j.+1 (W i) (hRegion i).1)).
Proof.
move=>hS.
have [W hRegions] := choice (fun i : I => hS i).
have [hRegion hSigns] := @all_tag I
  (fun i => @is_compact_polyhedral_region R j.+1 (W i)) _
  (fun i => cid (hRegions i)).
have [e hData] := choice hSigns.
exists W,hRegion,e;split;first by move=>i;exact:(hData i).1.
split;first by move=>i;exact:(hData i).2.1.
split;first by move=>i;exact:(hData i).2.2.1.
move=>i;exact:(hData i).2.2.2.
Qed.
