(** Federer (1969), 4.1.32, p. 393: for
    a common closed sign region, an original region
    either contains it or meets it only in one
    cutting hyperplane. This is the geometric reason
    the common-cell multiplicity is constant almost
    everywhere. Every closed boundary is retained.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  finfun classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  PolyhedralFiniteArrangement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [polyhedral_arrangement_region_inclusion]:
    each common closed region is contained in an
    original finite-inequality region, or their
    intersection is carried by one original cutting
    hyperplane, supporting the last proposition of
    4.1.32, p. 393. The ambient base,
    original region and common region may all be
    empty, and the covectors need not be effective
    until the separate dimension theorem is applied. *)
Theorem polyhedral_arrangement_region_inclusion (R:realType) m q
    (K W:set (R_n R m)) (a:'I_q->Hom (R_n R m) R^o)
    (c:'I_q->R) (P:pred 'I_q) (sign:{ffun 'I_q->bool}):
  (forall x,W x<->forall k,P k->a k x<=c k)->
  (@polyhedral_arrangement_region R m q K a c sign `<=` W) \/
    exists k:'I_q,
      (@polyhedral_arrangement_region R m q K a c sign `&` W) `<=`
        [set x:R_n R m|a k x=c k].
Proof.
move=>hW.
case hAll:[forall k,P k==>sign k].
- left;move=>x [_ hSides];apply:(hW x).2=>k hPk.
  have hSign:sign k:=(implyP ((forallP hAll) k)) hPk.
  have h:=hSides k;by rewrite hSign in h.
- right;have hNot:~~[forall k,P k==>sign k] by rewrite hAll.
  move/forallPn:hNot=>[k hFailure].
  rewrite negb_imply in hFailure;move/andP:hFailure=>[hPk hSign].
  exists k=>x [[_ hSides] hxW].
  have hLower:c k<=a k x.
    have h:=hSides k;by rewrite (negbTE hSign) in h.
  have hUpper:a k x<=c k:=(hW x).1 hxW k hPk.
  apply/eqP;by rewrite eq_le hUpper hLower.
Qed.
