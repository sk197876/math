(** Menne (2010), 3.13, p. 386. The top exterior powers of two
    linear contractions differ by at most their operator norm
    difference times the dimension. Use the existing multilinear
    telescoping estimate on the pullbacks of the top form. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanLinearMaps
  EuclideanCoordinateForms EuclideanHomOperator FiniteCoordinates
  RealNormUP AlternatingForms AlternatingDual AlternatingPairing
  PairingLinear Bilinear ExteriorIndices ExteriorDeterminant FiniteExteriorPowers
  CurrentCoefficientNorms
  CurrentFormPullbackDifferenceBound MapSliceBallForm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DeterminantContraction.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation H := (Hom V V).
Local Notation Op := (@euclidean_operator_norm R m m).
Local Notation h2 := (euclidean_two_nonzero R).
Local Notation form_norm := (@current_form_comass R h2 m m).
Local Notation norm_laws := (@current_form_comass_real_norm R h2 m m).
Local Notation det_hom F := (euclidean_det (hom_as_linear F)).

Theorem menne_determinant_contraction_difference (F G : H) (error : R) :
  0 <= error -> Op F <= 1 -> Op G <= 1 -> Op (F-G) <= error ->
  `|det_hom F - det_hom G| <= m%:R * error.
Proof.
move=> error_nonnegative bound_F bound_G bound_difference.
pose phi := map_slice_volume_form h2 m.
have phi_nonzero : phi != 0.
  apply/eqP=> zero_phi.
  have pair_one := @euclidean_coordinate_products_dual R h2 m m
    (Lambda_top m) (Lambda_top m).
  rewrite eqxx in pair_one.
  change (pairing (e_lambda (@coordinate_basis R m) (val (Lambda_top m))) phi
    = (1 : R)) in pair_one.
  by rewrite zero_phi (bil0r (@pairing_bilinear R V R^o m)) in pair_one;
    move/eqP: pair_one; rewrite eq_sym oner_eq0.
have positive_phi : 0 < form_norm phi.
  by rewrite (real_norm_positive norm_laws.1 norm_laws.2).
have bound := @current_form_fixed_pullback_difference_bound R h2 m m m
  F G 1 error phi (lexx _) error_nonnegative bound_F bound_G bound_difference.
rewrite !(A_m_dual_det h2 (@coordinate_basisP R m)) -scalerBl
  (real_seminorm_scale norm_laws.1) expr1n mulr1 in bound.
rewrite [form_norm phi * error]mulrC mulrA in bound.
by move: bound; rewrite ler_pM2r.
Qed.

End DeterminantContraction.
