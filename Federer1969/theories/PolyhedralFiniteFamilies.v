(** Federer (1969), 4.1.32, pp. 392–393:
    finite families in the existing rectangular
    decomposition remain in the same original compact
    polyhedral index. Apply the preceding subgroup
    and real subspace laws, with arbitrary finite
    index types.  *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals.
From Federer Require Import Hom ModuleQuotient RealNormUP NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces SmoothCompactSet PolyhedralCurrentAlgebra PolyhedralCurrentUnion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section PolyhedralFiniteFamilies.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Variable U:set (R_n R n).
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation C:=(@current_space R h2 n U hU m).
Variable I:finType.

(** Source for [integral_polyhedral_fixed_finite_family]:
    the old finite rectangular simplex family is
    integral polyhedral in one common original K,
    supporting the enclosing-box proof of 4.1.32,
    p. 393. Empty finite families are included. *)
Theorem integral_polyhedral_fixed_finite_family
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (T:I->C):
  (forall i,@integral_polyhedral_current_class R h2 n m U hU K (T i))->
    @integral_polyhedral_current_class R h2 n m U hU K (\sum_i T i).
Proof.
move=>hT;elim/big_rec:_=>[|i S hI hS].
- exact:integral_polyhedral_current_zero.
- exact:integral_polyhedral_current_add (hT i) hS.
Qed.

(** Source for [integral_polyhedral_union_finite_family]:
    any finite sum of original integral compact
    chains remains in the union, supporting
    4.1.32, p. 393. *)
Theorem integral_polyhedral_union_finite_family (T:I->C):
  (forall i,@is_integral_polyhedral_current R h2 n m U hU (T i))->
    @is_integral_polyhedral_current R h2 n m U hU (\sum_i T i).
Proof.
move=>hT;elim/big_rec:_=>[|i S hI hS].
- exact:integral_polyhedral_union_zero.
- exact:integral_polyhedral_union_add (hT i) hS.
Qed.

(** Source for [real_polyhedral_fixed_weighted_family]:
    the original real fixed-K space contains
    every finite real weighted family, required by
    the final paragraph of 4.1.32, p. 393. *)
Theorem real_polyhedral_fixed_weighted_family
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (a:I->R) (T:I->C):
  (forall i,@polyhedral_current_subspace R h2 n m U hU K (T i))->
    @polyhedral_current_subspace R h2 n m U hU K (\sum_i a i*:T i).
Proof.
move=>hT;elim/big_rec:_=>[|i S hI hS].
- exact:subspace_zero.
- exact:subspace_add (subspace_scale (a i) (hT i)) hS.
Qed.
End PolyhedralFiniteFamilies.
