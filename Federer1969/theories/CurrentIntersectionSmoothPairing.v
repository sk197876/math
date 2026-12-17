(** Federer (1969), 4.3.20, p. 461. The coefficient of the
    restricted Cartesian product is the dual contraction
    along the diagonal, by 1.6.5, pp. 25–26. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import Hom HomogeneousHom BoundedHom TensorUP Bilinear AlgebraUP GradedComponents
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockCoordinates
  EuclideanBlockLinear EuclideanBlockLinearMaps FiniteCoordinates FiniteExteriorPowers EuclideanCoordinateForms
  ExteriorAlgebra ExteriorGrading ExteriorMaps ExteriorHomogeneousProducts AlternatingForms ScalarCoefficients
  AlternatingPairing AlternatingProduct AlternatingDual AlternatingExtension InteriorAssociativity InteriorNaturality
  DualityMaps RightInteriorHom LeftInteriorHom ProductSpaceMaps ProductContractionAlgebra
  ProductSpaceIdentity CurrentCartesianVectorProduct CurrentDualityCoefficients
  MapSliceBallForm CurrentIntersectionMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothPairing.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R (n+n)%N).
Local Notation W := (GRing.Lmodule.clone R (X * X)%type _).
Local Notation f := (hom_as_linear (@current_intersection_difference R n)).
Local Notation g := (hom_as_linear (@current_intersection_diagonal R n)).
Local Notation vol := (map_slice_volume_form h2 n).
Local Notation a := (@euclidean_first_injection_map R n n).
Local Notation b := (@euclidean_last_injection_map R n n).
Local Notation wedgeF := (form_wedge h2 (scalar_bilinear R)).
Local Notation J := (hom_as_linear (@HomMap R W Y (@euclidean_block_join R n n)
  (introT (asboolP _) (@euclidean_block_join_linear R n n)))).

Local Lemma intersection_join_difference w : f (J w) = FedererProduct.f_map X w.
Proof.
case: w=> x y.
exact: (@current_intersection_differenceE R n x y).
Qed.

Local Lemma intersection_join_diagonal x : J (FedererProduct.g_map X x) = g x.
Proof. exact: (esym (@current_intersection_diagonalE R n x)). Qed.

Local Lemma intersection_join_product k l (xi : exterior_power X k) (eta : exterior_power X l) :
  exterior_algebra_map J
    (wedge (exterior_algebra_map (FedererProduct.P_map X) (component_val xi))
      (exterior_algebra_map (FedererProduct.Q_map X) (component_val eta))) =
  component_val (current_cartesian_vector_product xi eta).
Proof.
rewrite (algebra_map_mul (exterior_algebra_map J)) !exterior_algebra_map_comp.
have eLeft x : linear_comp J (FedererProduct.P_map X) x = a x by [].
have eRight x : linear_comp J (FedererProduct.Q_map X) x = b x by [].
rewrite (exterior_algebra_map_eq eLeft) (exterior_algebra_map_eq eRight).
by [].
Qed.

(** Source for [current_intersection_smooth_fibre_pairing]: the
    first displayed coefficient calculation of Federer 4.3.20,
    p. 461, applying the exterior contraction identity of 1.6.5,
    pp. 25–26, to the actual block coordinates. The exponent
    (n+k)l has the parity of the printed integer (n-k)l. *)
Theorem current_intersection_smooth_fibre_pairing k l d (hl : (l<=n)%N)
    (e : (n+d=k+l)%N) (e' : (n-l+d=k)%N)
    (xi : exterior_power X k) (eta : exterior_power X l) (theta : A_m Y R^o d) :
  pairing (current_cartesian_vector_product xi eta)
    (form_reindex e (wedgeF (A_m_dual f vol) theta)) =
  (-1:R)^+((n+k) * l)%N * pairing xi (form_reindex e'
    (wedgeF (@current_duality_lower_coefficient R h2 n l hl eta) (A_m_dual g theta))).
Proof.
case: (leqP k n)=> hk; last first.
  have -> := @exterior_power_above_dimension R n X (@coordinate_basis R n)
    (@coordinate_basisP R n) h2 k hk xi.
  by rewrite (bil0l (@current_cartesian_vector_product_bilinear R n n k l))
    !(bil0l (@pairing_bilinear R _ R^o _)) mulr0.
pose lower := @current_duality_lower_coefficient R h2 n l hl eta.
have h := @product_space_contraction_hom R h2 X n (@coordinate_basis R n)
  (@coordinate_basisP R n) vol k l xi eta.
have eOdd : odd (n-k) = odd (n+k).
  have hN := congr1 odd (subnK hk).
  rewrite oddD in hN.
  rewrite oddD -hN.
  by case: (odd k); case: (odd (n-k)).
have eSign : (-1:R)^+((n-k) * l)%N = (-1:R)^+((n+k) * l)%N.
  by rewrite -[LHS]signr_odd -[RHS]signr_odd !oddM eOdd.
rewrite eSign in h.
have eVol : hom_comp (form_homogeneous vol)
    (hom_of_linear (exterior_algebra_map (FedererProduct.f_map X))) =
  hom_comp (form_homogeneous (A_m_dual f vol))
    (hom_of_linear (exterior_algebra_map J)).
  apply: hom_ext=> x.
  change (form_homogeneous vol (exterior_algebra_map (FedererProduct.f_map X) x) =
    form_homogeneous (A_m_dual f vol) (exterior_algebra_map J x)).
  rewrite (@form_pullback_hom R Y X f n vol).
  change (form_homogeneous vol (exterior_algebra_map (FedererProduct.f_map X) x) =
    form_homogeneous vol (exterior_algebra_map f (exterior_algebra_map J x))).
  rewrite (@exterior_algebra_map_comp R W Y X J f x).
  by rewrite (@exterior_algebra_map_eq R W X (linear_comp f J) (FedererProduct.f_map X)
    intersection_join_difference).
have eLower : right_interior_hom (component_val eta) (form_homogeneous vol) =
    form_homogeneous lower.
  apply: hom_ext=> x.
  rewrite right_interior_homE /lower /current_duality_lower_coefficient.
  symmetry; exact: D_pE.
have hImage := congr1 (exterior_algebra_map J) h.
rewrite /product_contraction_hom /diagonal_contraction_hom eVol eLower
  left_interior_hom_natural intersection_join_product linearZ exterior_algebra_map_comp in hImage.
rewrite (@exterior_algebra_map_eq R X Y (linear_comp J (FedererProduct.g_map X)) g
  intersection_join_diagonal) in hImage.
rewrite !pairing_form_homogeneous /pairing_homogeneous !form_reindexE !form_wedge_hom.
rewrite -(@left_interior_diagram R h2 Y (component_val (current_cartesian_vector_product xi eta))
  (form_homogeneous (A_m_dual f vol)) (form_homogeneous theta)).
rewrite hImage (linZ (hom_linear (form_homogeneous theta))).
rewrite (@form_pullback_hom R X Y g d theta).
by rewrite -(@left_interior_diagram R h2 X (component_val xi)
  (form_homogeneous lower) (hom_comp (form_homogeneous theta) (hom_of_linear (exterior_algebra_map g)))).
Qed.
End CurrentIntersectionSmoothPairing.
