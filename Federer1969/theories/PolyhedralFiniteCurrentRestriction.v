(** Federer (1969), 4.1.32, p. 393: finite
    common closed-side cuts preserve each original
    polyhedral class and its exact compact intersection.
    Induct on the actual finite family, using the
    original single-cut theorem and literal measurable
    restriction intersection, without redefining the classes.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMeasurableRestriction
  CurrentMeasurableRestrictionWhole CurrentMeasurableRestrictionIntersection
  PolyhedralCurrentAlgebra PolyhedralHalfspaceGeometry PolyhedralHalfspaceRestriction
  HalfspaceCurrentRestriction PolyhedralFiniteHalfspaces FiniteHalfspaceCurrentRestriction
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureSplit MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralFiniteCurrentRestriction.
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

(** Source for [polyhedral_finite_restriction_from_closed_cuts]:
    the finite iteration of the printed single-halfspace
    proposition of 4.1.32, p. 393. The original
    class is supplied through its already proved cut
    and monotonicity laws; no extra premise is retained
    in the integral or real conclusions below. *)
Lemma polyhedral_finite_restriction_from_closed_cuts
    (P:Index->C->Prop)
    (hMonotone:forall K L:Index,
      smooth_compact_carrier K `<=` smooth_compact_carrier L->
      forall T,P K T->P L T)
    (hCut:forall (a:Hom X R^o) (c:R) (K:Index) (T:C),P K T->
      forall hT:represented T,
      P (@polyhedral_halfspace_compact_index R n Full K a c)
        (@halfspace_current_restriction R h2 n m Full hFull a c T hT)):
  forall q (a:'I_q->Hom X R^o) (c:'I_q->R) (K:Index) (T:C),
    P K T->forall hT:represented T,
    P (@polyhedral_finite_halfspace_index R n q K a c)
      (@finite_halfspace_current_restriction R h2 n m q Full hFull a c T hT).
Proof.
elim=>[|q ih] a c K T hPoly hT.
- pose mu:=@NormalisedCurrent.measure R h2 n m Full hFull T hT.
  pose hm:=distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
  pose A:set FT:=[set x|@polyhedral_finite_halfspaces R n 0%N a c (set_val x)].
  pose hA:=@finite_halfspace_current_restriction_measurable R h2 n m 0%N
    Full hFull a c T hT.
  have hSet:A=setT.
    apply/seteqP;split;first by move=>x _.
    move=>x _ i; exfalso; by have := ltn_ord i; rewrite ltn0.
  have hCurrent:=@current_measurable_restriction_set_congruence R h2 n m
    Full hFull T hT A setT hA (measure_measurable_whole hm) hSet.
  rewrite current_measurable_restriction_whole in hCurrent.
  change (P (@polyhedral_finite_halfspace_index R n 0%N K a c)
    (@current_measurable_restriction R h2 n m Full hFull T hT A hA)).
  rewrite hCurrent;apply:(hMonotone K);last exact:hPoly.
  move=>x hx;split;first exact:hx.
  move=>i; exfalso; by have := ltn_ord i; rewrite ltn0.
- pose aTail:=fun i:'I_q=>a (lift ord0 i).
  pose cTail:=fun i:'I_q=>c (lift ord0 i).
  pose K1:=@polyhedral_halfspace_compact_index R n Full K (a ord0) (c ord0).
  pose S:=@halfspace_current_restriction R h2 n m Full hFull
    (a ord0) (c ord0) T hT.
  pose hS:=@halfspace_current_restriction_representable R h2 n m Full hFull
    (a ord0) (c ord0) T hT.
  have hPolyS:=hCut (a ord0) (c ord0) K T hPoly hT.
  have hTail:=ih aTail cTail K1 S hPolyS hS.
  pose mu:=@NormalisedCurrent.measure R h2 n m Full hFull T hT.
  pose hm:=distribution_representation_measure
    (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 n m Full hFull T hT)).
  pose A:set FT:=[set x|a ord0 (set_val x)<=c ord0].
  pose B:set FT:=[set x|@polyhedral_finite_halfspaces R n q aTail cTail (set_val x)].
  pose F:set FT:=[set x|@polyhedral_finite_halfspaces R n q.+1 a c (set_val x)].
  pose hA:=@halfspace_current_restriction_measurable R h2 n m Full hFull
    (a ord0) (c ord0) T hT.
  pose hB:=@finite_halfspace_current_restriction_measurable R h2 n m q
    Full hFull aTail cTail T hT.
  pose hBS:=@finite_halfspace_current_restriction_measurable R h2 n m q
    Full hFull aTail cTail S hS.
  pose hF:=@finite_halfspace_current_restriction_measurable R h2 n m q.+1
    Full hFull a c T hT.
  pose hAB:=@measure_measurable_intersection R FT mu hm A B hA hB.
  have hIntersection:=@current_measurable_restriction_intersection R h2 n m
    Full hFull T hT A hA hS B hB hBS hAB.
  have hSets:(A `&` B)=F.
    apply/seteqP;split.
    * move=>x [hHead hSides] i;case:(unliftP ord0 i)=>[k ->|->].
      -- exact:hSides k.
      -- exact:hHead.
    * move=>x hSides;split;first exact:hSides ord0.
      move=>i;exact:hSides (lift ord0 i).
  have hRename:=@current_measurable_restriction_set_congruence R h2 n m
    Full hFull T hT (A `&` B) F hAB hF hSets.
  have hCurrent:@finite_halfspace_current_restriction R h2 n m q
      Full hFull aTail cTail S hS=
      @finite_halfspace_current_restriction R h2 n m q.+1 Full hFull a c T hT.
    exact:eq_trans hIntersection hRename.
  rewrite -hCurrent.
  apply:(hMonotone (@polyhedral_finite_halfspace_index R n q K1 aTail cTail));
    last exact:hTail.
  move=>x [[hx hHead] hSides];split;first exact:hx.
  move=>i;case:(unliftP ord0 i)=>[k ->|->].
  * exact:hSides k.
  * exact:hHead.
Qed.

(** Source for [integral_polyhedral_finite_halfspace_restriction]:
    every original integral chain remains integral after
    all finite common affine cuts, with index exactly
    K intersected with all closed sides, supporting the
    final proposition of 4.1.32, p. 393. *)
Theorem integral_polyhedral_finite_halfspace_restriction q
    (a:'I_q->Hom X R^o) (c:'I_q->R) (K:Index) (T:C):
  @integral_polyhedral_current_class R h2 n m Full hFull K T->
  forall hT:represented T,
  @integral_polyhedral_current_class R h2 n m Full hFull
    (@polyhedral_finite_halfspace_index R n q K a c)
    (@finite_halfspace_current_restriction R h2 n m q Full hFull a c T hT).
Proof.
apply:(polyhedral_finite_restriction_from_closed_cuts
  (P:=@integral_polyhedral_current_class R h2 n m Full hFull)).
- move=>K0 K1 hIn S hS;exact:(@integral_polyhedral_current_monotone R h2 n m Full hFull
    K0 K1 hIn S hS).
- move=>b d K0 S hS hRep.
  exact:(@integral_polyhedral_halfspace_restriction R h2 n b d m K0 S hS hRep).
Qed.

(** Source for [real_polyhedral_finite_halfspace_restriction]:
    the same exact common-cut assertion for the original
    real algebraic span, required by the last paragraph
    of 4.1.32, p. 393. No closure or extra
    boundedness premise replaces original real polyhedral membership. *)
Theorem real_polyhedral_finite_halfspace_restriction q
    (a:'I_q->Hom X R^o) (c:'I_q->R) (K:Index) (T:C):
  @polyhedral_current_subspace R h2 n m Full hFull K T->
  forall hT:represented T,
  @polyhedral_current_subspace R h2 n m Full hFull
    (@polyhedral_finite_halfspace_index R n q K a c)
    (@finite_halfspace_current_restriction R h2 n m q Full hFull a c T hT).
Proof.
apply:(polyhedral_finite_restriction_from_closed_cuts
  (P:=fun K0 S=>@polyhedral_current_subspace R h2 n m Full hFull K0 S)).
- move=>K0 K1 hIn S hS;exact:(@polyhedral_current_monotone R h2 n m Full hFull
    K0 K1 hIn S hS).
- move=>b d K0 S hS hRep.
  exact:(@real_polyhedral_halfspace_restriction R h2 n b d m K0 S hS hRep).
Qed.
End PolyhedralFiniteCurrentRestriction.
