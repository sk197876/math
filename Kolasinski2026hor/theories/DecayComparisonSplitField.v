(** MK2, proof of Lemma 9.13. The smooth tangent projector
    gives the tangent and normal parts of the ambient test
    used in Simon's divergence formula. Both parts vanish
    wherever the original test vanishes. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm HilbertFormCompactness RealNormUP FiniteCoordinates
  EuclideanHomInnerCharts EuclideanHomOperator EuclideanHomCompositionBound HomSpaceTopology
  NormRegularity NormRegularityOperations NormRegularityBilinear NormBoundedBilinearUP TangentConeUP.
From Allard Require Import AllardOrthogonalProjectors.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonSplitField.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation T := (Hom E E).
Local Notation NT := (inner_norm (@euclidean_hom_inner_productP R n n)).
Local Notation hT := (inner_norm_real_norm (@euclidean_hom_inner_productP R n n)).
Local Notation OP := (@coordinate_basisP R n).
Local Notation Tan := (norm_tangent_cone N).

Theorem mk2_9_13_comparison_split_field (U M : set E) (S : E -> T) (g : E -> E) :
  norm_class_all_orders hN hT U S -> norm_class_all_orders hN hN U g ->
  (forall z, M z -> U z -> is_orthogonal_projector IP OP k (S z) /\
    forall v, (exists u, S z u = v) <-> Tan M z v) ->
  let gtan z := S z (g z) in
  let gnor z := g z-gtan z in
  [ /\ norm_class_all_orders hN hN U gtan,
    norm_class_all_orders hN hN U gnor,
    (forall z, M z -> U z -> Tan M z (gtan z)),
    (forall z v, M z -> U z -> Tan M z v -> P v (gnor z) = 0) &
    forall z, g z = 0 -> gtan z = 0 /\ gnor z = 0 ].
Proof.
move=> smooth_S smooth_g projection gtan gnor.
pose ev (F : T) (v : E) := F v.
have bounded_ev : norm_bounded_bilinear NT N N ev.
  split.
  - split; last by move=> F; exact: hom_linear.
    by move=> v c F G; rewrite /ev hom_addE hom_scaleE.
  - exists 1; split; first exact: ler01.
    move=> F v; rewrite mul1r.
    apply: le_trans (@hom_operator_norm_bound R E E P P IP IP n _ OP F v) _.
    change (euclidean_operator_norm F * N v <= NT F * N v).
    apply: ler_wpM2r; first exact: inner_norm_nonnegative.
    exact: (@euclidean_operator_le_hilbert_norm R n n F).
have smooth_tan j : norm_class hN hN U gtan j.
  exact: (@norm_class_bilinear R E T E E N NT N N hN hT hN hN U S g ev j
    bounded_ev (smooth_S j) (smooth_g j)).
split; first exact: smooth_tan.
- move=> j; exact: (norm_class_subtract (smooth_g j) (smooth_tan j)).
- move=> z Mz Uz; apply: ((projection z Mz Uz).2 (gtan z)).1.
  by exists (g z).
- move=> z v Mz Uz Tv.
  have [is_S range_S] := projection z Mz Uz.
  have [u <-] := (range_S v).2 Tv.
  rewrite /gnor /gtan (bilBr (inner_bilinear IP))
    -(orthogonal_projector_symmetric is_S) (orthogonal_projector_idempotent is_S).
  by rewrite subrr.
- by move=> z zero; rewrite /gnor /gtan zero (lin0 (hom_linear (S z))) subr0.
Qed.

End DecayComparisonSplitField.
