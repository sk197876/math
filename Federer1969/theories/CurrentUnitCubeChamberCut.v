(** Federer (1969), 4.1.32, p. 393: restrict
    the actual preceding cube/prism identity to its
    increasing coordinate chamber. Its distinguished simplex
    has coefficient one and full support in the chamber;
    every other closed cut is flat and carried by a
    coordinate-equality hyperplane. Reuse the old support
    obstruction, not a new simplex integration construction.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentIntegrationCriterion
  OrientedRectangleDomain ScalarSegmentFactors CurrentScalarRectangle
  OrientedSimplexCurrentSealed OrientedSimplexNormal CompactCurrentSetRestriction
  PolyhedralConvexCellDefinitions IncreasingCubeVertices IncreasingCubeChamber
  IncreasingCubeSimplexRestriction CompactPolyhedralRestrictionAlgebra
  CurrentUnitCubePrismDecomposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CurrentUnitCubeChamberCut.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Local Notation Full:=(fun d=>fun _:R_n R d=>True).
Local Notation hFull:=(fun d (x:R_n R d) (_:True)=>@norm_full_domain_interior R
  (R_n R d) (inner_norm (@euclidean_inner_productP R d)) x).
Local Notation C:=(fun d=>@current_space R h2 d (Full d) (hFull d) d).
Local Notation represented:=(fun d=>@is_integration_representable_current R h2 d d
  (Full d) (hFull d)).
Local Notation F:=(fun d (v:'I_(d.+1)->R_n R d)=>@OrientedSimplexCurrent.value R h2 d d v).
Local Notation chamber:=(fun d=>@increasing_cube_chamber R d).
Local Notation hRegion:=(fun d=>@increasing_cube_chamber_polyhedral R d).
Local Notation Cut:=(fun d (T:C d) (hT:represented d T)=>
  @current_compact_set_restriction R h2 d d (Full d) (hFull d)
    (chamber d) (hRegion d).1 T hT).

(** Source for [cube_inverted_simplex_cut_zero]: the original
    inverted-coordinate simplex cut vanishes in every ambient
    dimension, supporting 4.1.32, p. 393. Dimension zero
    has no coordinate pair and selects no fictitious plane. *)
Local Lemma cube_inverted_simplex_cut_zero d (v:'I_(d.+1)->R_n R d)
    (i k:'I_d) (hik:(i<k)%N) (hOrder:forall r,v r i<=v r k)
    (hT:represented d (F d v)):Cut d (F d v) hT=0.
Proof.
case:d v i k hik hOrder hT=>[|j] v i k hik hOrder hT.
- by have := ltn_ord i; rewrite ltn0.
- exact:(@inverted_simplex_chamber_restriction_zero R h2 j v i k hik hOrder hT).
Qed.

(** Source for [increasing_cube_current_elimination]: restriction
    of the original finite signed cube identity leaves its
    coefficient-one increasing simplex. Its vertex order,
    current normalization and literal closed cut are retained,
    supporting the cell model in 4.1.32, p. 393. *)
Theorem increasing_cube_current_elimination d (I:finType) (e:I) (c:I->R)
    (v:I->'I_(d.+1)->R_n R d) (T:C d) (hT:represented d T):
  T=\sum_(r:I) c r*:F d (v r)->c e= 1->
  is_increasing_cube_vertices (v e)->
  (forall r:I,r!=e->exists i k:'I_d,(i<k)%N /\forall s,v r s i<=v r s k)->
  Cut d T hT=F d (v e).
Proof.
move=>hSum hCoefficient hIncreasing hOther.
pose S:=fun r:I=>F d (v r).
pose hMembers:=fun r:I=>(@oriented_simplex_current_normal R h2 d d (v r)).1.1.
have hSumRep:represented d (\sum_(r:I) c r*:S r).
  by rewrite /S -hSum.
have hEqual:=@compact_polyhedral_restriction_congruence R h2 d d
  (Full d) (hFull d) (chamber d) (hRegion d) T (\sum_(r:I) c r*:S r)
  hT hSumRep hSum.
have hCutSum:=@compact_polyhedral_restriction_sequence_sum R h2 d d
  (Full d) (hFull d) (chamber d) (hRegion d) I (index_enum I) c S hMembers hSumRep.
rewrite hEqual hCutSum (bigD1 e) // hCoefficient scale1r.
have hRest:(\sum_(r:I|r!=e) c r*:Cut d (S r) (hMembers r))=0.
  apply:big1=>r hr.
  have[i [k [hik hOrder]]]:=hOther r hr.
  rewrite (@cube_inverted_simplex_cut_zero d (v r) i k hik hOrder (hMembers r)).
  exact:scaler0.
rewrite hRest.
change (Cut d (S e) (hMembers e)+0=F d (v e)).
rewrite addr0.
exact:(@increasing_cube_simplex_chamber_fixed R h2 d (v e) (hMembers e) hIncreasing).
Qed.

(** Source for [current_unit_cube_chamber_cut]: the actual
    original unit rectangle, cut by the increasing chamber,
    is its original ordered path simplex, supporting
    4.1.32, p. 393, directly from the previously proved
    prism identity of 4.1.11, p. 366. Every original
    representation witness and dimension zero are retained. *)
Theorem current_unit_cube_chamber_cut (f:seq (R*R))
    (hT:represented
      (oriented_rectangle_dimension (@scalar_segment_factors R f))
      (@current_scalar_rectangle R h2 f)):
  all (fun a=>a==(0,1)) f->
  forall w:'I_((oriented_rectangle_dimension (@scalar_segment_factors R f)).+1)->
      R_n R (oriented_rectangle_dimension (@scalar_segment_factors R f)),
    is_increasing_cube_vertices w->
    Cut (oriented_rectangle_dimension (@scalar_segment_factors R f))
      (@current_scalar_rectangle R h2 f) hT=
      F (oriented_rectangle_dimension (@scalar_segment_factors R f)) w.
Proof.
move=>hUnit w hW.
have[I [e [c [v [hSum [hCoefficient [hIncreasing [_ hOther]]]]]]]]:=
  @current_unit_cube_distinguished_simplex_decomposition R h2 f hUnit.
have hCut:=@increasing_cube_current_elimination
  (oriented_rectangle_dimension (@scalar_segment_factors R f))
  I e c v (@current_scalar_rectangle R h2 f) hT hSum hCoefficient hIncreasing hOther.
have hVertices:v e=w:=increasing_cube_vertices_unique hIncreasing hW.
by rewrite hVertices in hCut.
Qed.
End CurrentUnitCubeChamberCut.
