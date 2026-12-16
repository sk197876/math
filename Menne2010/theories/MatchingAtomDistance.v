(** Menne (2010), proof of Lemma 3.15(6), pp. 397–398.
    An atom in the first multiple point lies within the matching
    distance of some atom in the second multiple point. *)
From mathcomp Require Import all_boot all_order all_algebra perm boolp
  classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric CoveringFamilyUP.
From Menne2010 Require Import MultiplePoints MatchingMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** The bound on a single atom uses the permutation that realises
    the minimum in the definition of the matching distance. *)
Theorem menne_matching_atom_distance (R : realType) (m Q : nat)
    (S T : menne_multiple_point_space (inner_metric_space (@euclidean_inner_productP R m)) Q)
    (x : inner_metric_space (@euclidean_inner_productP R m)) :
  menne_qpoint_support S x -> exists2 y, menne_qpoint_support T y &
    mdist x y <= menne_matching_distance S T.
Proof.
have [a <-] := menne_qpoint_tuple_exists S.
have [b <-] := menne_qpoint_tuple_exists T.
move/menne_qpoint_supportE/tnthP=> [i ->].
pose p := menne_optimal_matching a b.
exists (tnth b (p i)); first by apply/menne_qpoint_supportE; exact: mem_tnth.
rewrite menne_matching_distanceE /menne_tuple_distance /menne_matching_length -/p.
rewrite -[in leLHS](ger0_norm (mdist_ge0 (tnth a i) (tnth b (p i)))) -sqrtr_sqr.
apply: ler_wsqrtr.
rewrite (bigD1 i) // lerDl.
by apply: sumr_ge0=> j _; exact: sqr_ge0.
Qed.
