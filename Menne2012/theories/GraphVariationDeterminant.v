(** Menne (2012), 2.6, p. 13. The Jacobian of a graph is the square
    root of its Gram determinant. In a vertical variation the Gram
    matrix is a quadratic polynomial in the variation parameter.
    The linear coefficient of its determinant is given by the trace. *)
From mathcomp Require Import all_boot all_order all_algebra poly matrix perm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section GraphVariationDeterminant.
Variables (R : comUnitRingType) (n : nat).
Local Notation C := (@polyC R).

Lemma menne2012_2_6_product_linear_coefficient p q :
  (p * q : {poly R})`_1 = p`_0 * q`_1 + p`_1 * q`_0.
Proof. by rewrite coefM big_ord_recl big_ord1 /= subn0. Qed.

Lemma menne2012_2_6_unit_constant_product (p : 'I_n -> {poly R}) :
  (forall i, (p i)`_0 = 1) ->
  (\prod_i p i)`_1 = \sum_i (p i)`_1.
Proof.
move=> p0.
have h : (\prod_i p i)`_0 = 1 /\ (\prod_i p i)`_1 = \sum_i (p i)`_1.
  apply: (big_ind2 (fun (t : {poly R}) (c : R) => t`_0 = 1 /\ t`_1 = c)).
  - by rewrite !coef1 /=.
  - move=> p' x q' y [p'0 p'1] [q'0 q'1].
    split; first by rewrite coef0M p'0 q'0 mulr1.
    by rewrite menne2012_2_6_product_linear_coefficient p'0 p'1 q'0 q'1 mul1r mulr1; apply: addrC.
  - by move=> i _; split.
exact: h.2.
Qed.

Definition menne2012_2_6_matrix_polynomial (A B D : 'M[R]_n) :=
  map_mx C A + 'X *: map_mx C B + 'X^2 *: map_mx C D.
Local Notation family := menne2012_2_6_matrix_polynomial.

Lemma menne2012_2_6_normalised_determinant_coefficient (B D : 'M[R]_n) :
  (\det (family 1%:M B D))`_1 = \tr B.
Proof.
pose P := family 1%:M B D.
have P0 i j : (P i j)`_0 = (i == j)%:R.
  by rewrite /P /family !mxE !coefD !coef0M coefX ?coefXn /= !mul0r !addr0 coefC.
have P1 i j : (P i j)`_1 = B i j.
  by rewrite /P /family !mxE !coefD !coefXM coefC /= coefXnM addr0 add0r coefC.
change ((\det P)`_1 = \tr B).
rewrite /determinant (bigD1 (1%g : 'S_n)) // coefD odd_perm1 mul1r.
rewrite (@menne2012_2_6_unit_constant_product (fun i => P i ((1%g : 'S_n) i))); last first.
  by move=> i; rewrite perm1 P0 eqxx.
have id_sum : (\sum_i (P i ((1%g : 'S_n) i))`_1) = \tr B.
  by rewrite /mxtrace; apply: eq_bigr=> i _; rewrite perm1 P1.
rewrite id_sum.
rewrite coef_sum big1 ?addr0 // => s s1.
have [i off_i] : exists i, s i != i.
  apply/existsP; rewrite -negb_forall; apply: contra s1=> all_fixed.
  by apply/eqP/permP=> i; apply/eqP; rewrite perm1 (forallP all_fixed).
pose j := s i.
have off_j : s j != j.
  change (s (s i) != s i); by rewrite (inj_eq perm_inj).
have zero0 a : s a != a -> (P a (s a))`_0 = 0.
  by move=> off_a; rewrite P0 eq_sym (negPf off_a).
have j_i : j != i := off_i.
rewrite menne2012_2_6_product_linear_coefficient (bigD1 i) //= coef0M
  menne2012_2_6_product_linear_coefficient (zero0 _ off_i) !mul0r add0r.
by rewrite (bigD1 j) //= coef0M (zero0 _ off_j) !mul0r !mulr0 addr0.
Qed.

Theorem menne2012_2_6_determinant_linear_coefficient (A B D : 'M[R]_n) :
  A \in unitmx ->
  (\det (family A B D))`_1 = \det A * \tr (invmx A *m B).
Proof.
move=> unit_A.
have factor : family A B D = map_mx C A *m family 1%:M (invmx A *m B) (invmx A *m D).
  by rewrite /family !mulmxDr -!scalemxAr -!map_mxM !mulmxA mulmxV // !mul1mx mulmx1.
rewrite factor det_mulmx det_map_mx mul_polyC coefZ.
by rewrite menne2012_2_6_normalised_determinant_coefficient.
Qed.

End GraphVariationDeterminant.
