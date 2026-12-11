(** Federer (1969), 4.1.32, p. 393: apply
    the original same closed cuts to a finite
    signed current identity. The earlier single-halfspace
    linearity and literal intersection laws give all
    finite-cut algebra. Original representation witnesses
    remain arbitrary.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion CurrentRepresentableLinear
  NormalisedCurrentSealed CurrentMeasurableRestriction CurrentMeasurableRestrictionWhole
  CurrentMeasurableRestrictionIntersection HalfspaceCurrentRestriction
  HalfspaceCurrentRestrictionAlgebra PolyhedralFiniteHalfspaces FiniteHalfspaceCurrentRestriction
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureSplit MeasureFiniteClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FiniteCurrentRestrictionAlgebra.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Variable U:set (R_n R n).
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation UT:=(current_domain R n U).
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation represented:=(@is_integration_representable_current R h2 n m U hU).
Local Notation Cut q a c T hT:=
  (@finite_halfspace_current_restriction R h2 n m q U hU a c T hT).

(** Source for [finite_current_restriction_congruence]: equal
    actual represented currents have the same original
    finite cuts with arbitrary witnesses, supporting the
    cube restriction in 4.1.32, p. 393. *)
Lemma finite_current_restriction_congruence q
    (a:'I_q->Hom (R_n R n) R^o) (c:'I_q->R)
    (T S:C) (hT:represented T) (hS:represented S):
  T=S->Cut q a c T hT=Cut q a c S hS.
Proof.
move=>hEqual;subst S.
have hProof:hT=hS:=Prop_irrelevance _ _.
by rewrite hProof.
Qed.

(** Source for [finite_current_restriction_empty]: no original
    cuts leave T unchanged, the finite-family base for
    4.1.32, p. 393, by 4.1.7's whole restriction. *)
Lemma finite_current_restriction_empty
    (a:'I_0->Hom (R_n R n) R^o) (c:'I_0->R) (T:C) (hT:represented T):
  Cut 0%N a c T hT=T.
Proof.
pose mu:=@NormalisedCurrent.measure R h2 n m U hU T hT.
pose hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT)).
pose A:set UT:=[set x|@polyhedral_finite_halfspaces R n 0%N a c (set_val x)].
pose hA:=@finite_halfspace_current_restriction_measurable R h2 n m 0%N U hU a c T hT.
have hSet:A=setT.
  apply/seteqP;split;first by move=>x _.
  move=>x _ i; exfalso; by have := ltn_ord i; rewrite ltn0.
have hRename:=@current_measurable_restriction_set_congruence R h2 n m U hU
  T hT A setT hA (measure_measurable_whole hm) hSet.
rewrite current_measurable_restriction_whole in hRename;exact:hRename.
Qed.

(** Source for [finite_current_restriction_successor]: the
    original finite conjunction is one first cut followed
    by the remaining cuts, literally by intersection,
    supporting the refinement algebra of 4.1.32, p. 393. *)
Lemma finite_current_restriction_successor q
    (a:'I_(q.+1)->Hom (R_n R n) R^o) (c:'I_(q.+1)->R)
    (T:C) (hT:represented T):
  Cut q.+1 a c T hT=
    Cut q (fun i=>a (lift ord0 i)) (fun i=>c (lift ord0 i))
      (@halfspace_current_restriction R h2 n m U hU (a ord0) (c ord0) T hT)
      (@halfspace_current_restriction_representable R h2 n m U hU
        (a ord0) (c ord0) T hT).
Proof.
pose mu:=@NormalisedCurrent.measure R h2 n m U hU T hT.
pose hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT)).
pose aTail:=fun i:'I_q=>a (lift ord0 i).
pose cTail:=fun i:'I_q=>c (lift ord0 i).
pose S:=@halfspace_current_restriction R h2 n m U hU (a ord0) (c ord0) T hT.
pose hS:=@halfspace_current_restriction_representable R h2 n m U hU
  (a ord0) (c ord0) T hT.
pose A:set UT:=[set x|a ord0 (set_val x)<=c ord0].
pose B:set UT:=[set x|@polyhedral_finite_halfspaces R n q aTail cTail (set_val x)].
pose F:set UT:=[set x|@polyhedral_finite_halfspaces R n q.+1 a c (set_val x)].
pose hA:=@halfspace_current_restriction_measurable R h2 n m U hU
  (a ord0) (c ord0) T hT.
pose hB:=@finite_halfspace_current_restriction_measurable R h2 n m q
  U hU aTail cTail T hT.
pose hBS:=@finite_halfspace_current_restriction_measurable R h2 n m q
  U hU aTail cTail S hS.
pose hF:=@finite_halfspace_current_restriction_measurable R h2 n m q.+1 U hU a c T hT.
pose hAB:=@measure_measurable_intersection R UT mu hm A B hA hB.
have hIntersection:=@current_measurable_restriction_intersection R h2 n m U hU
  T hT A hA hS B hB hBS hAB.
have hSet:(A `&` B)=F.
  apply/seteqP;split.
  - move=>x [hHead hTail] i;case:(unliftP ord0 i)=>[k ->|->].
    + exact:hTail k.
    + exact:hHead.
  - move=>x hSides;split;first exact:hSides ord0.
    move=>i;exact:hSides (lift ord0 i).
have hRename:=@current_measurable_restriction_set_congruence R h2 n m U hU
  T hT (A `&` B) F hAB hF hSet.
exact:esym (eq_trans hIntersection hRename).
Qed.

(** Source for [finite_current_restriction_linear]: all
    original finite closed cuts preserve real linear
    combinations, by repeated use of the already proved
    single-cut law, supporting 4.1.32, p. 393. *)
Theorem finite_current_restriction_linear q
    (a:'I_q->Hom (R_n R n) R^o) (c:'I_q->R) b
    (T S:C) (hT:represented T) (hS:represented S)
    (hSum:represented (b*:T+S)):
  Cut q a c (b*:T+S) hSum=b*:Cut q a c T hT+Cut q a c S hS.
Proof.
elim:q a c T S hT hS hSum=>[|q ih] a c T S hT hS hSum.
- by rewrite !finite_current_restriction_empty.
- rewrite !finite_current_restriction_successor.
  pose T0:=@halfspace_current_restriction R h2 n m U hU (a ord0) (c ord0) T hT.
  pose S0:=@halfspace_current_restriction R h2 n m U hU (a ord0) (c ord0) S hS.
  pose hT0:=@halfspace_current_restriction_representable R h2 n m U hU
    (a ord0) (c ord0) T hT.
  pose hS0:=@halfspace_current_restriction_representable R h2 n m U hU
    (a ord0) (c ord0) S hS.
  pose hSum0:=@represented_current_linear R h2 n m U hU b T0 S0 hT0 hS0.
  have hFirst:=@halfspace_restriction_linear R h2 n m U hU (a ord0) (c ord0)
    b T S hT hS hSum.
  have hCongruence:=@finite_current_restriction_congruence q
    (fun i=>a (lift ord0 i)) (fun i=>c (lift ord0 i))
    (@halfspace_current_restriction R h2 n m U hU (a ord0) (c ord0)
      (b*:T+S) hSum) (b*:T0+S0)
    (@halfspace_current_restriction_representable R h2 n m U hU
      (a ord0) (c ord0) (b*:T+S) hSum) hSum0 hFirst.
  rewrite hCongruence;exact:ih.
Qed.

(** Source for [finite_current_restriction_zero]: the original
    zero current remains zero after every finite closed
    cut, supporting empty sums in 4.1.32, p. 393. *)
Theorem finite_current_restriction_zero q
    (a:'I_q->Hom (R_n R n) R^o) (c:'I_q->R) (hZero:represented (0:C)):
  Cut q a c 0 hZero=0.
Proof.
elim:q a c hZero=>[|q ih] a c hZero.
- exact:finite_current_restriction_empty.
- rewrite finite_current_restriction_successor.
  have hFirst:=@halfspace_restriction_zero R h2 n m U hU
    (a ord0) (c ord0) hZero.
  have hRename:=@finite_current_restriction_congruence q
    (fun i=>a (lift ord0 i)) (fun i=>c (lift ord0 i))
    (@halfspace_current_restriction R h2 n m U hU (a ord0) (c ord0) 0 hZero)
    0 (@halfspace_current_restriction_representable R h2 n m U hU
      (a ord0) (c ord0) 0 hZero) hZero hFirst.
  by rewrite hRename;exact:ih.
Qed.
End FiniteCurrentRestrictionAlgebra.
