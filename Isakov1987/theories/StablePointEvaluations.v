(** Isakov (1987), Lemma 1, p. 284 of the English translation.
    Bound the inverse of the finite evaluation system, then
    keep twice that bound when each evaluation row is perturbed
    by a sufficiently small amount. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanLinearMaps InnerProductUP InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP LinearBasis FiniteBasisCriterion InnerOrthogonality
  FiniteSpans FiniteDualDimension Annihilator OrthonormalFamilies FiniteLinearInverseField NormFiniteLinearBound NormDifferentialUP
  UniformEllipticCoefficients.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StablePointEvaluations.
Variables (R : realType) (d : nat).
Local Notation E := (R_n R d).
Local Notation P := (@euclidean_inner_product R d).
Local Notation IP := (@euclidean_inner_productP R d).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Variable rows : 'I_d -> E.

Theorem isakov_lemma_1_original_coefficient_bound :
  is_basis rows ->
  exists C : R, 0 < C /\
    forall c B, 0 <= B -> (forall j, `|P c (rows j)| <= B) -> N c <= C*B.
Proof.
move=> basis_rows.
pose values (c : E) : E := [ffun j => P c (rows j)].
have linear_values : linear values.
  move=> a c b; apply/ffunP=> j; rewrite /values !ffunE.
  by rewrite -(inner_coordinateE IP (rows j)) linearP !inner_coordinateE.
pose L := @HomMap R E E values (asboolT linear_values).
have entry c j : L c j = P c (rows j) by rewrite /L /values ffunE.
have injective_L : injective L.
  move=> a b same.
  have zero_rows j : P (a-b) (rows j) = 0.
    by rewrite -(inner_coordinateE IP (rows j)) linearB !inner_coordinateE -!entry same subrr.
  have span : in_finite_span rows (a-b).
    exists (fun j => dual_basis basis_rows j (a-b)).
    exact: (@basis_vector_expansion R E d rows basis_rows (a-b)).
  have zero_norm := @inner_orthogonal_span R E P IP d rows (a-b) (a-b) zero_rows span.
  have square_zero : (N (a-b))^+2 = 0 by rewrite inner_norm_sqr.
  have vector_zero : a-b = 0.
    apply/eqP; rewrite -(inner_norm_eq0 IP) -sqrf_eq0 square_zero.
    by [].
  by apply/eqP; rewrite -subr_eq0 vector_zero.
have [M [ML _]] := @finite_injective_linear_inverse_exists R E d _ (@coordinate_basisP R d) L injective_L.
have [b [b0 bounded]] := @norm_finite_linear_bounded R E E N N hN hN d _ (@coordinate_basisP R d) M.
exists (1+b*d%:R); split.
  apply: lt_le_trans ltr01 _; by rewrite lerDl mulr_ge0 ?ler0n.
move=> c B B0 C_B.
have value_bound : N (L c) <= d%:R*B.
  apply: le_trans (@euclidean_norm_coordinate_sum R d (L c)) _.
  have total : (d%:R:R)*B = \sum_(j < d) B.
    by rewrite sumr_const card_ord mulr_natl.
  rewrite total.
  apply: ler_sum=> j _; by rewrite entry.
have inverse_value := bounded (L c).
rewrite ML in inverse_value.
apply: le_trans inverse_value _.
apply: le_trans (ler_wpM2l b0 value_bound) _.
nra.
Qed.

Theorem isakov_lemma_1_stable_coefficient_bound (nearby : 'I_d -> E) (C delta : R) :
  0 < C -> 0 <= delta -> 2*C*delta <= 1 ->
  (forall c B, 0 <= B -> (forall j, `|P c (rows j)| <= B) -> N c <= C*B) ->
  (forall j, N (rows j-nearby j) <= delta) ->
  forall c B, 0 <= B -> (forall j, `|P c (nearby j)| <= B) -> N c <= 2*C*B.
Proof.
move=> C0 delta0 small original distance c B B0 at_nearby.
have bound j : `|P c (rows j)| <= B+delta*N c.
  have subtract : P c (rows j-nearby j) = P c (rows j)-P c (nearby j).
    rewrite (inner_symmetric IP c (rows j-nearby j)) -(inner_coordinateE IP c) linearB
      !inner_coordinateE.
    by rewrite (inner_symmetric IP (rows j) c) (inner_symmetric IP (nearby j) c).
  have difference : P c (rows j) = P c (nearby j)+P c (rows j-nearby j).
    by rewrite subtract addrC subrK.
  rewrite difference; apply: le_trans (ler_normD _ _) _.
  apply: lerD (at_nearby j) _.
  apply: le_trans (inner_cauchy IP c (rows j-nearby j)) _.
  rewrite [delta * N c]mulrC.
  exact (@ler_wpM2l R (N c) (inner_norm_nonnegative IP c) (N (rows j-nearby j)) delta (distance j)).
have upper := original c _ (addr_ge0 B0 (mulr_ge0 delta0 (inner_norm_nonnegative IP c))) bound.
have small_times := ler_wpM2r (inner_norm_nonnegative IP c) small.
nra.
Qed.

End StablePointEvaluations.
