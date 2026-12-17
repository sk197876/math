(** Federer (1969), 4.3.11, p. 449: in the projection coordinates the
    unit volume form contracts the positive top vector to the positive
    vertical vector. This is the initial-index case of 1.5.2, p. 22. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanCoordinateForms EuclideanBlockLinearMaps
  ExteriorGrading GradedComponents ExteriorAlgebra ExteriorMaps ExteriorHomogeneousProducts
  FiniteExteriorPowers AlternatingForms AlternatingDual AlternatingExtension
  CovectorProducts ScalarCoefficients OneFormIdentification OneFormLinear OneFormProducts ProductMissingCovector
  CovectorProductNaturality AnnihilatingBlockPairing LeftInterior
  CurrentVectorContraction CurrentCartesianVectorProduct CurrentCartesianCoordinateOrientation
  MapSliceBallForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CoordinateOrientation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k : nat.
Local Notation X := (R_n R (n+k)).
Local Notation Y := (R_n R n).
Local Notation W := (R_n R k).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation i := (@euclidean_first_injection_map R n k).
Local Notation j := (@euclidean_last_injection_map R n k).
Local Notation top d := (e_lambda (@coordinate_basis R d) (ord_tuple d)).
Local Notation Omega := (@map_slice_volume_form R h2 n).
Local Notation vertical := (exterior_power_map (hom_as_linear j) k (top k)).

(** Source for [slice_transverse_coordinate_orientation]: the normalized
    vector on the right of Federer 4.3.11, p. 449, for the displayed
    coordinate projection. The complementary block has the orientation
    in the diagram of 3.2.10, p. 248. *)
Lemma slice_transverse_coordinate_orientation :
  @current_vector_contraction R h2 X n k (top (n+k))
    (A_m_dual (hom_as_linear p) Omega) = vertical.
Proof.
pose a q := A_m_dual (hom_as_linear p) (@euclidean_coordinate_form R n q).
pose e := fun q => i (@coordinate_basis R n q).
have hDual u v : one_hom (a u) (e v) = if u == v then 1 else 0.
  rewrite /a /e one_hom_dualE.
  change (one_hom (@euclidean_coordinate_form R n u)
    (@euclidean_first_block R n k (@euclidean_first_injection R n k (@coordinate_basis R n v))) =
    if u == v then 1 else 0).
  rewrite euclidean_first_block_injectionK one_homE.
  exact: euclidean_coordinate_form_dual.
have hZero u x : one_hom (a u) (hom_as_linear j x) = 0.
  rewrite /a one_hom_dualE.
  change (one_hom (@euclidean_coordinate_form R n u) (p (j x)) = 0).
  have hPj : p (j x) = 0 := @euclidean_first_block_last_injection R n k x.
  by rewrite hPj (lin0 (hom_linear (one_hom (@euclidean_coordinate_form R n u)))).
have hVolume : A_m_dual (hom_as_linear p) Omega =
    one_forms_wedge h2 (scalar_bilinear R) 1 a.
  by rewrite /map_slice_volume_form omega_lambda_top_product one_forms_wedge_natural.
have hWhole := congr1 component_val (@current_cartesian_coordinate_orientation R n k).
rewrite /current_cartesian_vector_product exterior_productE exterior_basis_product_natural in hWhole.
apply: val_inj.
change (component_val (@current_vector_contraction R h2 X n k (top (n+k))
  (A_m_dual (hom_as_linear p) Omega)) = component_val vertical).
rewrite /current_vector_contraction exterior_reindexE left_interiorE hVolume -hWhole.
exact: (@annihilating_block_contraction R h2 W X (hom_as_linear j) n e a hDual hZero k (top k)).
Qed.
End CoordinateOrientation.
