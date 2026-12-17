(** Federer (1969), 4.3.20, p. 461. In the changed coordinates,
    appending the second factor's top form extracts the
    restriction of the other form to the first factor. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp reals.
From Federer Require Import Hom HomogeneousHom BoundedHom Bilinear GradedAlgebra GradedComponents
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockLinearMaps
  FiniteCoordinates FiniteExteriorPowers EuclideanCoordinateForms
  ExteriorGrading ExteriorMaps ExteriorHomogeneousProducts ExteriorAnticommutativity ExteriorDeterminant
  ExteriorAlgebra ExteriorOperatorEstimate AlternatingForms AlternatingPairing AlternatingProduct AlternatingDual AlternatingExtension
  CovectorProducts CovectorProductNaturality OneFormProducts OneFormLinear ScalarCoefficients
  ComassWedgeSymmetry AnnihilatingBlockPairing CurrentCartesianVectorProduct
  MapSliceBallForm SliceIteratedTopTests.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CurrentIntersectionProductVolume.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R (n+n)%N).
Local Notation P := (hom_as_linear (@euclidean_first_injection_map R n n)).
Local Notation Q := (hom_as_linear (@euclidean_last_injection_map R n n)).
Local Notation q := (hom_as_linear (@euclidean_last_block_map R n n)).
Local Notation basis := (@coordinate_basis R n).
Local Notation dual := (@euclidean_coordinate_form R n).
Local Notation top := (e_lambda basis (ord_tuple n)).
Local Notation vol := (map_slice_volume_form h2 n).
Local Notation wedgeF := (form_wedge h2 (scalar_bilinear R)).

(** Source for [current_intersection_volume_unit]: the original
    dual coordinate products in Federer 4.3.1, p. 437. *)
Lemma current_intersection_volume_unit : pairing top vol = 1.
Proof.
have h := @euclidean_coordinate_products_dual R h2 n n (Lambda_top n) (Lambda_top n).
by rewrite eqxx in h.
Qed.

(** Source for [current_intersection_top_form_expansion]: the
    scalar test alpha times Omega in Federer 4.3.20, p. 461,
    with Omega as in 4.3.1, p. 437. *)
Lemma current_intersection_top_form_expansion (theta : A_m X R^o n) :
  theta = pairing top theta *: vol.
Proof. exact: (@slice_iterated_top_form_expansion R h2 n theta). Qed.

Local Lemma intersection_product_volume_unit k (xi : exterior_power X k) (psi : A_m Y R^o k) :
  pairing (current_cartesian_vector_product xi top) (wedgeF psi (A_m_dual q vol)) =
  pairing xi (A_m_dual P psi).
Proof.
pose e i := Q (basis i).
pose omega i := A_m_dual q (dual i).
have hDual i j : one_hom (omega i) (e j) = if i==j then 1 else 0.
  rewrite /omega /e one_homE A_m_dualE.
  change (dual i [tuple @euclidean_last_block R n n (@euclidean_last_injection R n n (basis j))] =
    if i==j then 1 else 0).
  by rewrite euclidean_last_block_injectionK euclidean_coordinate_form_dual.
have hZero i x : one_hom (omega i) (P x) = 0.
  rewrite /omega one_homE A_m_dualE.
  change (dual i [tuple @euclidean_last_block R n n (@euclidean_first_injection R n n x)] = 0).
  by rewrite euclidean_last_block_first_injection -one_homE linear0.
have eOmega : A_m_dual q vol = one_forms_wedge h2 (scalar_bilinear R) 1 omega.
  by rewrite /map_slice_volume_form omega_lambda_top_product one_forms_wedge_natural.
have eTop : exterior_power_map Q n top = e_lambda e (ord_tuple n).
  exact: exterior_map_indexed_product.
have hBase := @annihilating_block_pairing R h2 X Y P n e omega hDual hZero k xi psi.
rewrite -eOmega -eTop -A_m_dual_pairing in hBase.
pose s := (-1:R)^+(k*n)%N.
have hs : s*s = 1 by rewrite -expr2 sqrr_sign.
have eW : component_val (current_cartesian_vector_product xi top) =
    s*:component_val (exterior_product (exterior_power_map Q n top) (exterior_power_map P k xi)).
  rewrite /current_cartesian_vector_product !exterior_productE.
  exact: (@exterior_anticommutative R Y k n _ _ (component_homogeneous _) (component_homogeneous _)).
rewrite (@form_wedge_reindex_swap R h2 Y k n) (bilZr (@pairing_bilinear R Y R^o (k+n)))
  pairing_form_homogeneous /pairing_homogeneous form_reindexE eW.
rewrite (linZ (hom_linear (form_homogeneous (wedgeF (A_m_dual q vol) psi)))) scalerA hs scale1r.
exact hBase.
Qed.

(** Source for [current_intersection_product_volume_pairing]:
    the fibre coefficient after the substitution in Federer
    4.3.20, p. 461, by the separated product convention in 4.1.8,
    p. 360, and the block pairing of 1.8.4, pp. 40–41. *)
Lemma current_intersection_product_volume_pairing k (xi : exterior_power X k)
    (psi : A_m Y R^o k) (theta : A_m X R^o n) :
  pairing (current_cartesian_vector_product xi top) (wedgeF psi (A_m_dual q theta)) =
  pairing top theta * pairing xi (A_m_dual P psi).
Proof.
rewrite {1}(current_intersection_top_form_expansion theta) linearZ
  (bilZr (form_wedge_bilinear h2 Y (scalar_bilinear R) k n))
  (bilZr (@pairing_bilinear R Y R^o (k+n))) intersection_product_volume_unit.
by [].
Qed.
End CurrentIntersectionProductVolume.
