(** Federer (1969), 4.1.32, p. 393: the
    boundary face sums have integral signs and
    finitely many terms. Apply the original compact
    union group and real-subspace laws from 4.1.22,
    p. 379.  *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom ModuleQuotient RealNormUP NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces PolyhedralCurrentAlgebra PolyhedralCurrentUnion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section PolyhedralUnionFiniteSums.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Variable U:set (R_n R n).
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation Integral:=(@is_integral_polyhedral_current R h2 n m U hU).

(** Source for [integral_polyhedral_union_signed]: signs
    (-1)^k preserve the original integral chain group,
    used for every face sum in 4.1.32,
    pp. 392–393. No real-scaling closure is assumed. *)
Lemma integral_polyhedral_union_signed (T:C):
  Integral T->forall k:nat,Integral (((-1:R)^+k)*:T).
Proof.
move=>hT;elim=>[|k ih].
- by rewrite expr0 scale1r.
- rewrite exprS mulN1r scaleNr;exact:integral_polyhedral_union_negate ih.
Qed.

(** Source for [integral_polyhedral_union_finite_sum]:
    every finite sum of original integral chains
    remains in the compact union, supporting
    Federer 4.1.32, p. 393. The empty
    sum uses the original empty compact index. *)
Theorem integral_polyhedral_union_finite_sum q (T:'I_q->C):
  (forall i,Integral (T i))->Integral (\sum_i T i).
Proof.
move=>hT;elim/big_rec:_=>[|i S hI hS].
- exact:integral_polyhedral_union_zero.
- exact:integral_polyhedral_union_add (hT i) hS.
Qed.

(** Source for [integral_polyhedral_union_alternating_sum]:
    the actual original alternating face sum is
    integral polyhedral when every face is,
    supporting 4.1.32, p. 393. *)
Theorem integral_polyhedral_union_alternating_sum q (T:'I_q->C):
  (forall i,Integral (T i))->
    Integral (\sum_(i : 'I_q) (-1:R)^+(i:nat)*:T i).
Proof.
move=>hT;apply:integral_polyhedral_union_finite_sum=>i.
exact (@integral_polyhedral_union_signed (T i) (hT i) (i:nat)).
Qed.
End PolyhedralUnionFiniteSums.
