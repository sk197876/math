(** Federer (1969), 4.1.32, p. 393: common
    cell cuts may discard identically zero covectors
    in every nonempty original finite-inequality region.
    Such an inequality already holds everywhere because
    it holds at one proved region member. This does
    not assume nonemptiness for the final current or
    for every arrangement piece.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct PolyhedralConvexCellDefinitions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_polyhedral_effective_inequalities]:
    a nonempty original compact polyhedral region has
    a finite defining list of nonzero covectors,
    supporting genuine affine face cuts in the last
    proposition of 4.1.32, p. 393. The list
    may be empty. The point witnessing nonemptiness
    is used only in the proof; it is not a
    new chosen region parameter. *)
Theorem compact_polyhedral_effective_inequalities (R:realType) m
    (W:set (R_n R m)):
  is_compact_polyhedral_region W->(exists x,W x)->
  exists s:seq (Hom (R_n R m) R^o*R),
    (forall p,p\in s->p.1!=0) /\
    forall x,W x<->forall p,p\in s->p.1 x<=p.2.
Proof.
move=>[_ [q [a [c hSides]]]] [x0 hx0].
pose allCuts:=[seq (a i,c i)|i<-enum 'I_q].
pose cuts:=[seq p<-allCuts|p.1!=0].
exists cuts;split.
- move=>p;rewrite /cuts mem_filter=>/andP [hp _];exact:hp.
- move=>x;split.
  + move=>hx p;rewrite /cuts mem_filter=>/andP [_ hp].
    move/mapP:hp=>[i _ ->];exact:(hSides x).1 hx i.
  + move=>hCuts;apply:(hSides x).2=>i.
    case:(eqVneq (a i) 0)=>[hZero|hNonzero].
    * have hBound:=(hSides x0).1 hx0 i.
      by rewrite hZero !hom_zeroE in hBound *.
    * have hMember:(a i,c i)\in cuts.
        rewrite /cuts mem_filter /= hNonzero /=.
        apply/mapP;exists i;first exact:mem_enum.
        reflexivity.
      exact:hCuts (a i,c i) hMember.
Qed.
