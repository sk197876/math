(** Federer (1969), 4.3.14, p. 453. The pullback of the standard
    time covector is the radial differential of 3.2.13, p. 250. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormDifferential EuclideanRadialDifferential EuclideanOneCoordinate
  EuclideanCoordinateForms FiniteCoordinates FiniteExteriorPowers ExteriorDeterminant CovectorProducts
  AlternatingForms OneFormIdentification OneFormLinear AlternatingPairing AlternatingDual
  MapSliceBallForm SliceIteratedTopTests.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CurrentConeRadialCovector.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation Omega := (@map_slice_volume_form R h2 1).
Local Notation Coeff := (@slice_iterated_top_form_coefficient R 1).

(** Federer (1969), 4.1.6, pp. 351–352, and 4.3.1, p. 437.
    The standard top form in one dimension is the coordinate covector. *)
Lemma current_cone_volume_one :
  Coeff Omega = 1 /\ Omega = @euclidean_coordinate_form R 1 ord0.
Proof.
have hPair := @euclidean_coordinate_products_dual R h2 1 1 (Lambda_top 1) (Lambda_top 1).
rewrite eqxx in hPair.
split; first exact hPair.
have hT : ord_tuple 1 = [tuple (ord0 : 'I_1)].
  by apply: eq_from_tnth => i; rewrite (ord1 i) tnth_ord_tuple.
have hCoeff : Coeff (@euclidean_coordinate_form R 1 ord0) = 1.
  rewrite /slice_iterated_top_form_coefficient hT pairing_e_lambda.
  change ((@euclidean_coordinate_form R 1 ord0) [tuple @coordinate_basis R 1 ord0] = 1).
  by rewrite euclidean_coordinate_form_dual eqxx.
have h := @slice_iterated_top_form_expansion R h2 1 (@euclidean_coordinate_form R 1 ord0).
by rewrite hCoeff scale1r in h.
Qed.

(** Federer (1969), 3.2.13, p. 250. This formula for the
    differential is used at nonzero points in 4.3.14, p. 453. *)
Definition current_cone_radial_covector (x : X) : A_m X R^o 1 :=
  one_form (inner_norm_gradient (@euclidean_inner_productP R n) x).

(** Federer (1969), 4.3.14, p. 453, and the original pullback of
    4.1.6, p. 354. Reading the first coordinate of the map
    differential gives the scalar radial covector. *)
Lemma current_cone_radial_volume_pullback (x : X) :
  A_m_dual (hom_as_linear (euclidean_radial_gradient x)) Omega =
    current_cone_radial_covector x.
Proof.
rewrite (current_cone_volume_one).2.
apply: one_hom_injective; apply: hom_ext=> y.
rewrite !one_homE A_m_dualE.
have -> : map_tuple (hom_as_linear (euclidean_radial_gradient x)) [tuple y] =
    [tuple euclidean_radial_gradient x y] by apply: val_inj.
rewrite /euclidean_coordinate_form /current_cone_radial_covector !one_formE.
pose a := inner_norm_gradient (@euclidean_inner_productP R n) x y.
change ((@euclidean_one_embed R a) ord0 = a).
by rewrite /euclidean_one_embed ffunE.
Qed.
End CurrentConeRadialCovector.
