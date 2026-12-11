(** Federer (1969), 4.1.32, p. 393: restrict
    the original signed cube identity to the literal
    compact finite-inequality chamber. The original finite
    cut algebra gives linearity and finite sums, without
    comparing normalized measures of different currents.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion CurrentRepresentableLinear
  NormalisedCurrentSealed CurrentMeasurableRestriction CurrentMeasurableRestrictionWhole
  CompactCurrentSetRestriction PolyhedralConvexCellDefinitions
  PolyhedralFiniteHalfspaces FiniteHalfspaceCurrentRestriction FiniteCurrentRestrictionAlgebra
  MeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CompactPolyhedralRestrictionAlgebra.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Variable U:set (R_n R n).
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation UT:=(current_domain R n U).
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation represented:=(@is_integration_representable_current R h2 n m U hU).
Variable W:set (R_n R n).
Hypothesis hRegion:@is_compact_polyhedral_region R n W.
Local Notation Restrict T hT:=(@current_compact_set_restriction R h2 n m U hU
  W hRegion.1 T hT).

(** Source for [compact_polyhedral_restriction_presentation]:
    every original finite presentation gives the same
    literal compact-region restriction, supporting the cube
    cut of 4.1.32, p. 393. The presentation is
    only proof data, not part of the current value. *)
Lemma compact_polyhedral_restriction_presentation q
    (a:'I_q->Hom (R_n R n) R^o) (c:'I_q->R):
  (forall x,W x<->forall i,a i x<=c i)->
  forall (T:C) (hT:represented T),Restrict T hT=
    @finite_halfspace_current_restriction R h2 n m q U hU a c T hT.
Proof.
move=>hDescription T hT.
pose A:set UT:=[set x|W (set_val x)].
pose B:set UT:=[set x|@polyhedral_finite_halfspaces R n q a c (set_val x)].
pose hA:=@compact_current_set_variation_measurable R h2 n m U hU
  W hRegion.1 T hT.
pose hB:=@finite_halfspace_current_restriction_measurable R h2 n m q U hU a c T hT.
apply:(@current_measurable_restriction_set_congruence R h2 n m U hU
  T hT A B hA hB).
apply/seteqP;split=>x hx.
- exact:(hDescription (set_val x)).1 hx.
- exact:(hDescription (set_val x)).2 hx.
Qed.

(** Source for [compact_polyhedral_restriction_congruence]: equal
    actual currents have the same original chamber cut,
    with every representation witness, supporting 4.1.32,
    p. 393. *)
Lemma compact_polyhedral_restriction_congruence (T S:C)
    (hT:represented T) (hS:represented S):
  T=S->Restrict T hT=Restrict S hS.
Proof.
move=>hEqual;subst S.
have hProof:hT=hS:=Prop_irrelevance _ _.
by rewrite hProof.
Qed.

(** Source for [compact_polyhedral_restriction_linear]: the
    same original compact region preserves real linear
    combinations, supporting the signed cube-simplex identity
    of 4.1.32, p. 393. *)
Theorem compact_polyhedral_restriction_linear b (T S:C)
    (hT:represented T) (hS:represented S) (hSum:represented (b*:T+S)):
  Restrict (b*:T+S) hSum=b*:Restrict T hT+Restrict S hS.
Proof.
have[q [a [c hDescription]]]:=hRegion.2.
rewrite !(compact_polyhedral_restriction_presentation hDescription).
exact:finite_current_restriction_linear.
Qed.

(** Source for [compact_polyhedral_restriction_zero]: the
    actual original zero current has zero region cut,
    including an empty region, supporting 4.1.32, p. 393. *)
Lemma compact_polyhedral_restriction_zero (hZero:represented (0:C)):
  Restrict 0 hZero=0.
Proof.
have[q [a [c hDescription]]]:=hRegion.2.
rewrite (compact_polyhedral_restriction_presentation hDescription).
exact:finite_current_restriction_zero.
Qed.

(** Source for [compact_polyhedral_restriction_scale]:
    scalar multiples retain the actual original
    compact-region cut, the zero-summand case of the
    preceding real-linear law, supporting common-cell
    multiplicities in 4.1.32, p. 393. Every
    original representation witness is retained. *)
Lemma compact_polyhedral_restriction_scale b (T:C)
    (hT:represented T) (hScaled:represented (b*:T)):
  Restrict (b*:T) hScaled=b*:Restrict T hT.
Proof.
pose hZero:=@represented_current_zero R h2 n m U hU.
pose hSum:=@represented_current_linear R h2 n m U hU b T 0 hT hZero.
have hLinear:=@compact_polyhedral_restriction_linear b T 0 hT hZero hSum.
have hInput:=@compact_polyhedral_restriction_congruence
  (b*:T+0) (b*:T) hSum hScaled (addr0 (b*:T)).
by rewrite hInput compact_polyhedral_restriction_zero addr0 in hLinear.
Qed.

(** Source for [represented_current_weighted_sequence_sum]: the
    old real-linear representation criterion applies to a
    finite signed simplex sum, supporting the restriction
    of the actual cube identity in 4.1.32, p. 393. *)
Lemma represented_current_weighted_sequence_sum (I:eqType) (s:seq I)
    (c:I->R) (S:I->C):
  (forall i,i\in s->represented (S i))->
  represented (\sum_(i<-s) c i*:S i).
Proof.
elim:s=>[|i s ih] hMembers.
- rewrite big_nil;exact:represented_current_zero.
- rewrite big_cons;apply:represented_current_linear.
  + exact:hMembers i (mem_head i s).
  + apply:ih=>k hk;apply:hMembers;by rewrite in_cons hk orbT.
Qed.

(** Source for [compact_polyhedral_restriction_sequence_sum]:
    the actual original region cut commutes with every
    finite signed sum, supporting elimination of the
    non-distinguished cube simplexes in 4.1.32, p. 393.
    Empty sums and arbitrary normalization witnesses remain. *)
Theorem compact_polyhedral_restriction_sequence_sum (I:eqType) (s:seq I)
    (c:I->R) (S:I->C) (hMembers:forall i,represented (S i))
    (hSum:represented (\sum_(i<-s) c i*:S i)):
  Restrict (\sum_(i<-s) c i*:S i) hSum=
    \sum_(i<-s) c i*:Restrict (S i) (hMembers i).
Proof.
elim:s hSum=>[|i s ih] hSum.
- pose hZero:=@represented_current_zero R h2 n m U hU.
  have hEmpty:(\sum_(i<-[::]) c i*:S i)=(0:C) by rewrite big_nil.
  have hCurrent:=@compact_polyhedral_restriction_congruence
    (\sum_(i<-[::]) c i*:S i) 0 hSum hZero hEmpty.
  by rewrite hCurrent compact_polyhedral_restriction_zero big_nil.
- pose Tail:=\sum_(k<-s) c k*:S k.
  pose hTail:=@represented_current_weighted_sequence_sum I s c S
    (fun k _=>hMembers k).
  pose hCombination:=@represented_current_linear R h2 n m U hU
    (c i) (S i) Tail (hMembers i) hTail.
  have hSplit:(\sum_(k<-i::s) c k*:S k)=c i*:S i+Tail by rewrite big_cons.
  have hCurrent:=@compact_polyhedral_restriction_congruence
    (\sum_(k<-i::s) c k*:S k) (c i*:S i+Tail) hSum hCombination hSplit.
  have hLinear:=@compact_polyhedral_restriction_linear (c i) (S i) Tail
    (hMembers i) hTail hCombination.
  by rewrite hCurrent hLinear (ih hTail) big_cons.
Qed.
End CompactPolyhedralRestrictionAlgebra.
