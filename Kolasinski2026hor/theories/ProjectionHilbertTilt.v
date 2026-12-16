(** MK2, proof of Lemma 8.2(r). Compare the squared Hilbert
    and operator norms using Allard 8.9(1)–(3). The trace
    difference is the sum of squared cross projections on
    an orthonormal frame of the second plane. *)
From mathcomp Require Import all_boot all_order all_algebra
  reals lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates TensorUP Hom HomInner EuclideanHomOperator HomSpaceTopology
  InnerProductUP InnerProductLaws InnerNorm Bilinear OrthonormalFamilies.
From Allard Require Import AllardOrthogonalProjectors AllardProjectionGapDecomposition
  AllardProjectionDifferenceNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ProjectionHilbertTilt.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation N := (inner_norm P).
Local Notation inner := (@euclidean_inner_product R n).
Local Notation Hilbert := (hom_norm P P basis).
Local Notation operator := (@euclidean_operator_norm R n n).
Local Notation scalar := (hom_inner P P basis).
Local Notation Id := (hom_of_linear (linear_id E)).

Theorem mk2_8_2_projector_hilbert_bound (S T : H) :
  is_orthogonal_projector P basis m S -> is_orthogonal_projector P basis m T ->
  Hilbert (S-T)^+2 <= 2 * m%:R * operator (S-T)^+2.
Proof.
move=> is_S is_T.
have diagonal U : is_orthogonal_projector P basis m U -> scalar U U = m%:R.
  move=> is_U; have [idempotent _ trace_U] := is_U.
  by rewrite (allard_2_3_5 is_U U).2 idempotent.
have [e [orthonormal e_T]] := (orthogonal_projector_frame P basis m T).1 is_T.
have frame_trace : scalar S T = \sum_i inner (S (e i)) (e i).
  by rewrite e_T frame_projector_hom_inner.
have frame_norm i : N (e i) = 1.
  apply: (@inner_norm_value R E inner P (e i) 1 ler01).
  by rewrite expr1n orthonormal eqxx.
have loss i : inner (S (e i)) (e i) + N ((Id-S) (e i))^+2 = 1.
  have h := allard_projector_pythagoras (orthogonal_projector_idempotent is_S)
    (orthogonal_projector_symmetric is_S) (e i).
  by rewrite frame_norm expr1n inner_norm_sqr
    (orthogonal_projector_symmetric is_S) (orthogonal_projector_idempotent is_S)
    (inner_symmetric P) in h.
have diff_squared : Hilbert (S-T)^+2 = 2 * (m%:R - scalar S T).
  pose h := hom_inner_productP P P basis.
  rewrite (inner_norm_sqr h) (bilBl (inner_bilinear h)) !(bilBr (inner_bilinear h)).
  change (scalar S S - scalar S T - (scalar T S - scalar T T) =
    2 * (m%:R - scalar S T)).
  rewrite (diagonal S is_S) (diagonal T is_T) (inner_symmetric h T S).
  ring.
have cross_sum : m%:R - scalar S T = \sum_i N ((Id-S) (e i))^+2.
  have card : (m%:R : R) = \sum_(i : 'I_m) (1 : R).
    by rewrite sumr_const card_ord.
  rewrite {1}card frame_trace -sumrB.
  apply: eq_bigr=> i _.
  by rewrite -(loss i) (addrC (inner (S (e i)) (e i))) addrK.
have fixed i : T (e i) = e i.
  rewrite {1}e_T frame_projectorE (bigD1 i) //= orthonormal eqxx scale1r.
  rewrite big1 ?addr0 // => j /negbTE ne.
  by rewrite orthonormal (eq_sym i j) ne scale0r.
have cross_bound i : N ((Id-S) (e i))^+2 <= operator (S-T)^+2.
  have [cross _ _ _ _] := allard_8_9_3 is_S is_T.
  have h := hom_operator_norm_bound P P basis (hom_comp (Id-S) T) (e i).
  change (is_true (N (hom_comp (Id-S) T (e i)) <=
    operator (hom_comp (Id-S) T) * N (e i))) in h.
  rewrite -cross hom_compE fixed frame_norm mulr1 in h.
  by rewrite ler_sqr ?nnegrE ?inner_norm_nonnegative ?hom_operator_norm_nonnegative.
rewrite diff_squared cross_sum.
have sum_bound : (\sum_i N ((Id-S) (e i))^+2) <= m%:R * operator (S-T)^+2.
  apply: le_trans (_ : \sum_(_ : 'I_m) operator (S-T)^+2 <= _).
  - by apply: ler_sum=> i _; exact: cross_bound.
  - by rewrite sumr_const card_ord mulr_natl.
have bound := ler_wpM2l (ler0n R 2) sum_bound.
by rewrite mulrA in bound.
Qed.

End ProjectionHilbertTilt.
