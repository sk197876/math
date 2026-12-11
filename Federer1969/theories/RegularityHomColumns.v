(** Federer (1969), 1.7.9, p. 35, as used in 5.2.15, pp. 556–558, and
    MK2.tex rem:H:iterate, l. 2502: for L in Hom(R^m, R^k) with the
    Euclidean (Hilbert–Schmidt) norm of 1.7.9,
    |L|^2 = sum_i |L(e_i)|^2, |L(e_i)| <= |L| and |L| <= sum_i |L(e_i)|. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP InnerNorm
  HilbertFormCompactness ClassOneWeakHarmonic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section RegularityHomColumns.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation e := (@coordinate_basis R m).

(** Source for [regularity_hom_norm_square_columns]: Federer 1.7.9, p. 35:
    |L|^2 = sum_i |L(e_i)|^2. *)
Lemma regularity_hom_norm_square_columns (L : H) :
  NH L ^+ 2 = \sum_(i < m) NY (L (e i)) ^+ 2.
Proof.
rewrite elliptic_hom_norm_square; apply: eq_bigr=> i _.
rewrite inner_norm_sqr /euclidean_inner_product.
by apply: eq_bigr=> j _; rewrite expr2.
Qed.

(** Source for [regularity_hom_column_le_norm]: Federer 1.7.9, p. 35:
    |L(e_i)| <= |L|. *)
Lemma regularity_hom_column_le_norm (L : H) (i : 'I_m) : NY (L (e i)) <= NH L.
Proof.
rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative //.
rewrite regularity_hom_norm_square_columns (bigD1 i) //= lerDl.
by apply: sumr_ge0=> j _; exact: sqr_ge0.
Qed.

(** Source for [regularity_hom_norm_columns]: Federer 1.7.9, p. 35, MK2
    rem:H:iterate, l. 2502: |L| <= sum_i |L(e_i)|. *)
Lemma regularity_hom_norm_columns (L : H) : NH L <= \sum_(i < m) NY (L (e i)).
Proof.
have hN0 i : 0 <= NY (L (e i)) := inner_norm_nonnegative _ _.
have hS0 : 0 <= \sum_(i < m) NY (L (e i)) by apply: sumr_ge0.
rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative //.
rewrite regularity_hom_norm_square_columns [X in _ <= X]expr2 mulr_suml.
apply: ler_sum=> i _; rewrite expr2; apply: ler_wpM2l=> //.
by rewrite (bigD1 i) //= lerDl; apply: sumr_ge0.
Qed.
End RegularityHomColumns.
