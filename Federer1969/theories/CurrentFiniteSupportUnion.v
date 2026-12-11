(** Federer (1969), 4.1.32, p. 393: the
    support of a finite simplex expression lies
    in the union of its containing
    planes. Reuse the actual support union
    law of 4.1.9, p. 363; no
    measure or compactness premise is introduced.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentSupportGeometry CurrentSupportLinearUnion CurrentSupportExtensionality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentFiniteSupportUnion.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Variable U:set (R_n R n).
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation support:=(@current_support R h2 n U hU m).
Variable D:set (R_n R n).

(** Source for [current_finite_weighted_support_subset]:
    every finite original real current sum keeps
    a common support constraint, supporting the
    containing-plane grouping in 4.1.32, p. 393.
    The constraining set need not be closed
    or compact, and the family may be empty. *)
Theorem current_finite_weighted_support_subset q (a:'I_q->R) (S:'I_q->C):
  (forall i,support (S i) `<=` D)->
  support (\sum_i a i*:S i) `<=` D.
Proof.
elim:q a S=>[|q ih] a S hS.
- rewrite big_ord0=>x hx;exfalso.
  exact:((@current_empty_support_iff_zero R h2 n m U hU (0:C)).2 (erefl 0) x hx).
- rewrite big_ord_recl=>x hx.
  have[hHead|hTail]:=@current_support_linear_union R h2 n m U hU
    (a ord0) (S ord0) (\sum_(i<q) a (lift ord0 i)*:S (lift ord0 i)) x hx.
  + exact:hS ord0 x hHead.
  + exact:ih (fun i=>a (lift ord0 i)) (fun i=>S (lift ord0 i))
      (fun i=>hS (lift ord0 i)) x hTail.
Qed.
End CurrentFiniteSupportUnion.
