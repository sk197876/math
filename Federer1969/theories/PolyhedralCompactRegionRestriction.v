(** Federer (1969), 4.1.32, p. 393: finite
    closed affine cuts preserve restrictions to the
    literal compact finite-inequality region, with exact
    original compact intersection. The region definition
    remains independent of its finite presentation; its
    presentation is eliminated only inside the proof.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMeasurableRestriction
  CurrentMeasurableRestrictionWhole CompactCurrentSetRestriction
  PolyhedralCurrentAlgebra PolyhedralConvexCellDefinitions PolyhedralFiniteHalfspaces
  FiniteHalfspaceCurrentRestriction PolyhedralFiniteCurrentRestriction MeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [polyhedral_compact_region_index]: the exact
    original index K intersect W used in the common
    refinement of 4.1.32, p. 393. This packages the
    literal compact intersection; W need not be nonempty. *)
Definition polyhedral_compact_region_index (R:realType) n
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n))
      (fun _=>True)) (W:set (R_n R n))
    (hW:@compact (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) W):
  smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n))
    (fun _=>True).
Proof.
refine (@Build_smooth_compact_set R (R_n R n)
  (inner_norm (@euclidean_inner_productP R n))
  (inner_norm_real_norm (@euclidean_inner_productP R n)) (fun _=>True)
  (smooth_compact_carrier K `&` W) (fun _ _=>Logic.I) _).
exact:compact_closedI (smooth_compact_is_compact K)
  (compact_closed (@metric_hausdorff R _) hW).
Defined.

Section PolyhedralCompactRegionRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X
  (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation FT:=(current_domain R n Full).
Local Notation C:=(@current_space R h2 n Full hFull m).
Local Notation Index:=(smooth_compact_set
  (inner_norm_real_norm (@euclidean_inner_productP R n)) Full).
Local Notation represented:=(@is_integration_representable_current R h2 n m Full hFull).

(** Source for [polyhedral_compact_region_from_finite_cuts]:
    eliminate an original finite region presentation using
    the preceding exact finite-cut law, supporting the
    common cell restriction in 4.1.32, p. 393.
    All abstract class hypotheses are discharged in the
    integral and real statements below. *)
Lemma polyhedral_compact_region_from_finite_cuts (P:Index->C->Prop)
    (hMonotone:forall K L:Index,
      smooth_compact_carrier K `<=` smooth_compact_carrier L->
      forall T,P K T->P L T)
    (hCuts:forall q (a:'I_q->Hom X R^o) (c:'I_q->R) (K:Index) (T:C),
      P K T->forall hT:represented T,
      P (@polyhedral_finite_halfspace_index R n q K a c)
        (@finite_halfspace_current_restriction R h2 n m q Full hFull a c T hT))
    (W:set X) (hRegion:@is_compact_polyhedral_region R n W) (K:Index) (T:C):
  P K T->forall hT:represented T,
  P (@polyhedral_compact_region_index R n K W hRegion.1)
    (@current_compact_set_restriction R h2 n m Full hFull W hRegion.1 T hT).
Proof.
move=>hPoly hT.
have[q [a [c hDescription]]]:=hRegion.2.
pose F:set FT:=[set x|@polyhedral_finite_halfspaces R n q a c (set_val x)].
pose hF:=@finite_halfspace_current_restriction_measurable R h2 n m q
  Full hFull a c T hT.
pose A:set FT:=[set x|W (set_val x)].
pose hA:=@compact_current_set_variation_measurable R h2 n m Full hFull
  W hRegion.1 T hT.
have hSet:F=A.
  apply/seteqP;split=>x hx.
  - exact:(hDescription (set_val x)).2 hx.
  - exact:(hDescription (set_val x)).1 hx.
have hCurrent:=@current_measurable_restriction_set_congruence R h2 n m
  Full hFull T hT F A hF hA hSet.
have hMember:=hCuts q a c K T hPoly hT.
change (P (@polyhedral_finite_halfspace_index R n q K a c)
  (@current_measurable_restriction R h2 n m Full hFull T hT F hF)) in hMember.
rewrite hCurrent in hMember.
apply:(hMonotone (@polyhedral_finite_halfspace_index R n q K a c));
  last exact:hMember.
move=>x [hx hSides];split;first exact:hx.
exact:(hDescription x).2 hSides.
Qed.

(** Source for [integral_polyhedral_compact_region_restriction]:
    an integral polyhedral current restricted to an original
    compact finite-inequality region remains integral with
    index exactly K intersect W, supporting 4.1.32,
    p. 393. The region presentation and all representation
    witnesses are eliminated internally. *)
Theorem integral_polyhedral_compact_region_restriction (W:set X)
    (hRegion:@is_compact_polyhedral_region R n W) (K:Index) (T:C):
  @integral_polyhedral_current_class R h2 n m Full hFull K T->
  forall hT:represented T,
  @integral_polyhedral_current_class R h2 n m Full hFull
    (@polyhedral_compact_region_index R n K W hRegion.1)
    (@current_compact_set_restriction R h2 n m Full hFull W hRegion.1 T hT).
Proof.
apply:(polyhedral_compact_region_from_finite_cuts
  (P:=@integral_polyhedral_current_class R h2 n m Full hFull)).
- move=>K0 K1 hIn S hS.
  exact:(@integral_polyhedral_current_monotone R h2 n m Full hFull K0 K1 hIn S hS).
- move=>q a c K0 S hS hRep.
  exact:(@integral_polyhedral_finite_halfspace_restriction R h2 n m q
    a c K0 S hS hRep).
Qed.

(** Source for [real_polyhedral_compact_region_restriction]: the
    same exact compact-region restriction preserves the original
    real algebraic polyhedral space, as required by the
    final paragraph of 4.1.32, p. 393. *)
Theorem real_polyhedral_compact_region_restriction (W:set X)
    (hRegion:@is_compact_polyhedral_region R n W) (K:Index) (T:C):
  @polyhedral_current_subspace R h2 n m Full hFull K T->
  forall hT:represented T,
  @polyhedral_current_subspace R h2 n m Full hFull
    (@polyhedral_compact_region_index R n K W hRegion.1)
    (@current_compact_set_restriction R h2 n m Full hFull W hRegion.1 T hT).
Proof.
apply:(polyhedral_compact_region_from_finite_cuts
  (P:=fun K0 S=>@polyhedral_current_subspace R h2 n m Full hFull K0 S)).
- move=>K0 K1 hIn S hS.
  exact:(@polyhedral_current_monotone R h2 n m Full hFull K0 K1 hIn S hS).
- move=>q a c K0 S hS hRep.
  exact:(@real_polyhedral_finite_halfspace_restriction R h2 n m q
    a c K0 S hS hRep).
Qed.
End PolyhedralCompactRegionRestriction.
