(** Giusti (2003), section 8.5, pp. 284–285, and Theorem 10.3, p. 352.
    The transformed coefficient pairs the two gradients after
    composition with the inverse differential of the boundary chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations Hom Bilinear InnerProductUP InnerNorm
  EuclideanInnerProduct EuclideanRankOneInner EuclideanRectangularAdjoint
  EuclideanForgetfulBasisImages SymmetricForms EllipticSystemForms EllipticSymbolOperator.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section BoundaryFlattening.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation r1 := (@euclidean_rank_one_hom R n k).
Variable A : S_m H R^o 2.
Variables (inv_diff : Hom X X) (jacobian_length : R).
Local Notation rho := (fun P : H => hom_comp P inv_diff).
Local Notation adj := (euclidean_rectangular_adjoint inv_diff).

Definition giusti_8_5_transformed_pair (P Q : H) : R^o :=
  jacobian_length * elliptic_form_value A (rho P) (rho Q).

Lemma giusti_8_5_transformed_pair_symmetric_bilinear :
  @is_symmetric_bilinear R H giusti_8_5_transformed_pair.
Proof.
have [h hSym] := elliptic_form_symmetric_bilinear A.
have hR := hom_precompose_linear (W:=Y) inv_diff.
split.
- split=> Q c P P'.
  + rewrite /giusti_8_5_transformed_pair (linD hR) (linZ hR) (bilDl h) (bilZl h).
    set L := elliptic_form_value A (rho P) (rho Q).
    set M := elliptic_form_value A (rho P') (rho Q).
    change (jacobian_length*(c*L+M) = c*(jacobian_length*L)+jacobian_length*M).
    ring.
  rewrite /giusti_8_5_transformed_pair (linD hR) (linZ hR) (bilDr h) (bilZr h).
  set L := elliptic_form_value A (rho Q) (rho P).
  set M := elliptic_form_value A (rho Q) (rho P').
  change (jacobian_length*(c*L+M) = c*(jacobian_length*L)+jacobian_length*M).
  ring.
by move=> P Q; rewrite /giusti_8_5_transformed_pair hSym.
Qed.

Definition giusti_8_5_transformed_form : S_m H R^o 2 :=
  two_form_of_bilinear giusti_8_5_transformed_pair_symmetric_bilinear.1
    giusti_8_5_transformed_pair_symmetric_bilinear.2.

Lemma giusti_8_5_transformed_formE P Q :
  elliptic_form_value giusti_8_5_transformed_form P Q =
  jacobian_length * elliptic_form_value A (rho P) (rho Q).
Proof. by rewrite /elliptic_form_value /giusti_8_5_transformed_form two_form_of_bilinearE. Qed.

Theorem giusti_8_5_transformed_legendre (c a : R) :
  0 <= jacobian_length -> 0 <= c -> 0 <= a ->
  (forall v, a * NX v <= NX (adj v)) ->
  (forall v w, c * (NX v)^+2 * (NY w)^+2 <= elliptic_form_value A (r1 v w) (r1 v w)) ->
  forall v w, jacobian_length * c * a^+2 * (NX v)^+2 * (NY w)^+2 <=
    elliptic_form_value giusti_8_5_transformed_form (r1 v w) (r1 v w).
Proof.
move=> hJ hc ha hLower hA v w.
rewrite giusti_8_5_transformed_formE !euclidean_rank_one_precomposition.
apply: le_trans _ (@ler_wpM2l R jacobian_length hJ _ _ (hA (adj v) w)).
have hNorm : (a*NX v)^+2 <= (NX (adj v))^+2.
  have hN0 : 0 <= a*NX v := mulr_ge0 ha (inner_norm_nonnegative _ _).
  have hN1 : 0 <= NX (adj v) := inner_norm_nonnegative _ _.
  by rewrite (@ler_pXn2r _ 2) ?nnegrE //; exact: hLower.
have hC : 0 <= jacobian_length*c*(NY w)^+2 := mulr_ge0 (mulr_ge0 hJ hc) (sqr_ge0 _).
have h := @ler_wpM2l R _ hC _ _ hNorm.
have e1 : jacobian_length*c*a^+2*(NX v)^+2*(NY w)^+2 =
    jacobian_length*c*(NY w)^+2*(a*NX v)^+2 by rewrite exprMn; ring.
have e2 : jacobian_length*(c*(NX (adj v))^+2*(NY w)^+2) =
    jacobian_length*c*(NY w)^+2*(NX (adj v))^+2 by ring.
by rewrite e1 e2.
Qed.
End BoundaryFlattening.
