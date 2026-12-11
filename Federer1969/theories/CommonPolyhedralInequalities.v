(** Federer (1969), 4.1.32, p. 393: finitely
    many genuine simplex regions have one common finite
    family of effective affine face cuts. Concatenate
    their preceding finite presentations and retain the
    predicate selecting each original region's inequalities.
    Duplicate equations do not change the region.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct PolyhedralConvexCellDefinitions
  EffectivePolyhedralInequalities.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [common_polyhedral_effective_inequalities]:
    a finite family of nonempty original compact
    polyhedral regions can use one common nonzero
    covector list and one inequality-selection predicate
    for each region, supporting 4.1.32, p. 393.
    The family may be empty; nonempty current or
    arrangement-region hypotheses are not introduced. *)
Theorem common_polyhedral_effective_inequalities (R:realType) m (I:finType)
    (W:I->set (R_n R m)):
  (forall i,is_compact_polyhedral_region (W i))->
  (forall i,exists x,W i x)->
  exists q (a:'I_q->Hom (R_n R m) R^o) (c:'I_q->R)
    (P:I->pred 'I_q),
    (forall k,a k!=0) /\
    forall i x,W i x<->forall k,P i k->a k x<=c k.
Proof.
move=>hRegion hNonempty.
have hPresent i:exists s:seq (Hom (R_n R m) R^o*R),
    (forall p,p\in s->p.1!=0) /\
    forall x,W i x<->forall p,p\in s->p.1 x<=p.2.
  exact:compact_polyhedral_effective_inequalities (hRegion i) (hNonempty i).
have[s hS]:=choice hPresent.
pose cuts:=flatten [seq s i|i<-enum I].
pose d:Hom (R_n R m) R^o*R:=(0,0).
pose a (k:'I_(size cuts)):=((nth d cuts k).1).
pose c (k:'I_(size cuts)):=((nth d cuts k).2).
pose P (i:I) (k:'I_(size cuts)):=nth d cuts k\in s i.
have hIn i p:p\in s i->p\in cuts.
  move=>hp;apply/flattenP;exists (s i);last exact:hp.
  apply/mapP;exists i;first exact:mem_enum.
  reflexivity.
have hEffective p:p\in cuts->p.1!=0.
  move/flattenP=>[t /mapP [i _ ->] hp];exact:(hS i).1 p hp.
exists (size cuts),a,c,P;split.
- move=>k;apply:hEffective;exact:(mem_nth d (ltn_ord k)).
- move=>i x;split.
  + move=>hx k hPk;exact:((hS i).2 x).1 hx (nth d cuts k) hPk.
  + move=>hCuts;apply:((hS i).2 x).2=>p hp.
    have hCut:p\in cuts:=hIn i p hp.
    have hIndex:(index p cuts<size cuts)%N by rewrite index_mem.
    pose k:'I_(size cuts):=Ordinal hIndex.
    have hNth:nth d cuts k=p:=nth_index d hCut.
    have hPk:P i k by rewrite /P hNth.
    have hBound:=hCuts k hPk.
    by rewrite /a /c hNth in hBound.
Qed.
