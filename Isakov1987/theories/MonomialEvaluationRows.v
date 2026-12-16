(** Isakov (1987), Lemma 1, p. 284 of the English translation.
    The rows consist of the distinct coordinate monomials.
    Each linear combination is an actual polynomial, and
    all its coefficients vanish if the polynomial is zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  PolynomialFunctions PolynomialComposition HomMonomorphisms ScalarPolynomialAlgebraSupport.
From Isakov1987 Require Import MonomialCoefficientUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MonomialEvaluationRows.
Variables (R : realType) (n r d : nat).
Local Notation E := (R_n R n).
Local Notation C := (R_n R d).
Local Notation A := {ffun 'I_n -> 'I_r.+1}.
Local Notation point_value a x := (\prod_i x i ^+ (a i)).
Local Notation dot := (@euclidean_inner_product R d).
Variable exponent : 'I_d -> A.

Definition isakov_lemma_1_monomial_row (x : E) : C := [ffun j => point_value (exponent j) x].
Local Notation row := isakov_lemma_1_monomial_row.

Lemma isakov_lemma_1_monomial_row_value (c : C) (x : E) :
  dot c (row x) = \sum_j c j*point_value (exponent j) x.
Proof.
rewrite /euclidean_inner_product.
by apply: eq_bigr=> j _; rewrite /row ffunE.
Qed.

Theorem isakov_lemma_1_monomial_row_polynomial (c : C) :
  exists P : PolynomialFunction E R^o, P =1 fun x => dot c (row x).
Proof.
have coordinate_poly i : @is_polynomial_function R E R^o (fun x => x i).
  have linear_coordinate : linear (fun x : E => (x i : R^o)).
    by move=> a x y; rewrite !ffunE.
  pose L := @HomMap R E R^o _ (asboolT linear_coordinate).
  exact: (@polynomial_linear R E R^o (hom_as_linear L)).
have monomial_poly (a : A) : @is_polynomial_function R E R^o (fun x => point_value a x).
  have product_poly (s : seq 'I_n) : @is_polynomial_function R E R^o
      (fun x => \prod_(i <- s) x i ^+ (a i)).
    elim: s=> [|i s ih].
    - have [p hp] := @composition_polynomial_constant R E R^o 1.
      by exists p=> x; rewrite big_nil; exact: hp.
    - have [p hp] := real_polynomial_multiply (real_polynomial_power (a i) (coordinate_poly i)) ih.
      by exists p=> x; rewrite big_cons; exact: hp.
  exact: product_poly.
have polynomial : @is_polynomial_function R E R^o (fun x => dot c (row x)).
  have equal : (fun x => dot c (row x)) = (fun x => \sum_j c j*point_value (exponent j) x).
    by apply: funext=> x; rewrite isakov_lemma_1_monomial_row_value.
  rewrite equal; apply: (@composition_polynomial_sum R E R^o 'I_d)=> j.
  exact: real_polynomial_multiply (@composition_polynomial_constant R E R^o (c j)) (monomial_poly _).
exists (@PolynomialMap R E R^o _ (asboolT polynomial)).
by [].
Qed.

Theorem isakov_lemma_1_monomial_row_separation :
  injective exponent -> forall c, (forall x, dot c (row x) = 0) -> c = 0.
Proof.
move=> distinct c vanishes.
pose a_coeff (a : A) := \sum_(j < d | exponent j == a) c j.
have zero_sum (x : E) : \sum_(a : A) a_coeff a * point_value a x = 0.
  rewrite -[RHS](vanishes x) isakov_lemma_1_monomial_row_value (partition_big exponent predT) //=.
  apply: eq_bigr=> a _; rewrite /a_coeff mulr_suml.
  by apply: eq_bigr=> j /eqP ->.
have zero_coordinates (x : 'I_n -> R) : \sum_(a : A) a_coeff a * point_value a x = 0.
  move: (zero_sum [ffun i => x i]); congr (_ = _).
  by apply: eq_bigr=> a _; congr (_ * _); apply: eq_bigr=> i _; rewrite ffunE.
have coefficients := @isakov_lemma_1_monomial_coefficients_unique R r n a_coeff zero_coordinates.
apply/ffunP=> j.
move: (coefficients (exponent j)); rewrite /a_coeff.
rewrite (eq_bigl (pred1 j)); last by move=> i; rewrite (inj_eq distinct).
by rewrite big_pred1_eq ffunE.
Qed.

End MonomialEvaluationRows.
