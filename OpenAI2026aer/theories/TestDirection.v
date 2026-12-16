(** OpenAI (2026), Lemma 2.5. Pass from bounds on the
    partial derivatives to the directional derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric FiniteCoordinates HilbertFormCompactness
  InnerProductUP InnerProductLaws OrthonormalFamilies.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors.
From CalderonZygmund1952 Require Import CompactPartial.
From OpenAI2026aer Require Import PotentialProfile.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TestDirection.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation E := (R_n R m).
Local Notation N := (inner_norm hA).
Local Notation e := (@coordinate_basis R m).
Local Notation abs := (fun x : R^o => `|x|).
Variables (p : E -> R) (u : 'I_m -> E -> R) (s H : R).
Hypothesis test : aer_bounded_test p u s H.

(** Source for [aer_test_direction]: blueprint lt:scalar.
    Expand in the coordinate basis and bound each component
    of the direction by its norm. *)
Lemma aer_test_direction (D : E -> Hom E R^o) :
  (forall x, has_norm_differential N abs setT p x (D x)) ->
  forall x v, `|D x v| <= m%:R*H*N v.
Proof.
move=> df x v.
have orth := @coordinate_basis_orthonormal R m.
have unit i : N (e i) = 1.
  by apply: inner_norm_value; [exact: ler01|rewrite orth eqxx /= expr1n].
have le i : `|D x (e i)| <= H.
  have eq := congr1 (fun g : E -> R => g x) (cz_partial_value df (aer_test_partial test i)).
  change (D x (e i) = u i x) in eq.
  by rewrite eq; exact (aer_partial_bound test i x).
rewrite -(hom_as_linearE (D x)) {1}(@orthonormal_expansion R E B hA m e
  (@coordinate_basisP R m) orth v) linear_sum.
apply: (le_trans (ler_norm_sum _ _ _)).
have eq : m%:R*H*N v = \sum_(i < m) (N v*H).
  by rewrite sumr_const card_ord -mulr_natl; ring.
rewrite eq; apply: ler_sum=> i _.
rewrite linearZ /= normrM.
have cauchy := inner_cauchy hA v (e i); rewrite unit mulr1 in cauchy.
exact (ler_pM (normr_ge0 _) (normr_ge0 _) cauchy (le i)).
Qed.
End TestDirection.
