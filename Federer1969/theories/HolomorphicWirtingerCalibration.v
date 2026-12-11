(** Federer (1969), 4.2.29, p. 434. The nonzero simple
    positive complex orientations are exactly the equality
    orientations of the normalized Wirtinger pairing. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates StandardHermitian StandardHermitianCoordinates
  HermitianUP HermitianRealImaginary ComplexEuclideanCoordinates
  ComplexPairCoordinates OrthogonalMaps
  ExteriorGrading ExteriorMaps ExteriorNorm ExteriorNormNaturality
  AlternatingForms AlternatingDual AlternatingPairing PairingLinear Bilinear
  SimpleVectors ComplexPairedVectors ComplexSimpleVectors ComplexOrientation
  TwoFormPowers HermitianRotation Wirtinger WirtingerPairedEquality.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicWirtingerComplex.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable V : lmodType (ComplexScalars.C R).
Variable H : V -> V -> ComplexScalars.C R.
Hypothesis hH : is_hermitian_product H.
Local Notation VR := (restricted_space (ComplexScalars.embed R) V).
Local Notation hHB := (hermitian_real_inner_product hH).
Local Notation eta m := (two_form_power h2 (hermitian_two_form hH) m).
Local Notation vol := (exterior_norm h2 hHB).

(** Source for [holomorphic_complex_wirtinger_positive]:
    the positive complex orientation in Federer 4.2.29,
    p. 434 is the equality orientation in 1.8.2, p. 40,
    by the original positive paired representation of 1.6.6. *)
Theorem holomorphic_complex_wirtinger_positive m
    (x : exterior_power VR (m+m)) :
  x != 0 -> simple x ->
  (@positive_complex_vector R V (m+m) x <->
    pairing x (eta m) = m`!%:R * vol x).
Proof.
move=> hx hs; split.
- move=> [_ [p [v [c [hm [hc e]]]]]].
  have emp : m = p := @complex_pair_count_unique (m+m)%N m p
    (erefl (m+m)%N) hm.
  subst p.
  have eX : x = c *: paired_complex_vector v by apply: val_inj; rewrite linearZ.
  rewrite eX exterior_norm_scale ger0_norm; last exact: ltW hc.
  rewrite (bilZl (@pairing_bilinear R VR R^o (m+m))).
  by rewrite (@wirtinger_paired_equality R h2 V H hH m v) mulrCA.
move=> he.
have [v hv] := (@wirtinger_equality R h2 V H hH m x hs).1 he.
have hPair : component_val x = 1 *: component_val (paired_complex_vector v).
  by rewrite scale1r hv.
split.
- have hOne : (1 : R) != 0 by rewrite oner_neq0.
  exact (@paired_representation_complex R V (m+m) x hx hs m v 1
    (erefl _) hOne hPair).
exists m, v, 1; split; first reflexivity.
split; [exact: ltr01 | exact: hPair].
Qed.
End HolomorphicWirtingerComplex.

Section HolomorphicWirtingerReal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation BR := (@euclidean_inner_product R (n+n)).
Local Notation hBR := (@euclidean_inner_productP R (n+n)).
Local Notation H := (@standard_hermitian_product R n).
Local Notation hH := (@standard_hermitian_productP R n).
Local Notation hB := (hermitian_real_inner_product hH).
Local Notation f := (hom_as_linear (@complex_from_real_coordinate_hom R n)).
Local Notation eta m := (two_form_power h2 (hermitian_two_form hH) m).

(** Source for [holomorphic_chain_wirtinger_form]: the
    normalized Wirtinger form from Federer 1.8.2, p. 40
    in the actual paired coordinates of 4.2.29, p. 434. *)
Definition holomorphic_chain_wirtinger_form m : A_m X R^o (m+m) :=
  (m`!%:R : R)^-1 *: A_m_dual f (eta m).

(** Source for [holomorphic_chain_wirtinger_positive]:
    positive complex simple orientations in Federer
    4.2.29, p. 434 are characterized by the exact norm
    equality on the corresponding real vectors. *)
Theorem holomorphic_chain_wirtinger_positive m (x : exterior_power X (m+m)) :
  x != 0 -> simple x ->
  (@positive_complex_vector R CX (m+m) (exterior_power_map f (m+m) x) <->
    pairing x (holomorphic_chain_wirtinger_form m) =
      exterior_norm h2 hBR x).
Proof.
move=> hx hs.
have hOrth : @is_orthogonal_map R X XR BR (hermitian_real_part H) f.
  move=> y z.
  rewrite standard_hermitian_real_coordinates.
  change (BR (complex_real_coordinates (complex_from_real_coordinates y))
    (complex_real_coordinates (complex_from_real_coordinates z)) = BR y z).
  by rewrite !complex_from_real_coordinatesK.
have hNorm := @exterior_norm_orthogonal_natural R h2 X XR BR
  (hermitian_real_part H) hBR hB f hOrth (m+m) x.
have hNonzero : exterior_power_map f (m+m) x != 0.
  by rewrite -(@exterior_norm_eq0 R h2 XR _ hB (m+m)) hNorm
    (@exterior_norm_eq0 R h2 X BR hBR (m+m)).
have hSimple := @exterior_power_map_simple R X XR f (m+m) x hs.
have h := @holomorphic_complex_wirtinger_positive R h2 CX H hH m
  (exterior_power_map f (m+m) x) hNonzero hSimple.
rewrite h /holomorphic_chain_wirtinger_form.
rewrite (bilZr (@pairing_bilinear R X R^o (m+m))) A_m_dual_pairing hNorm.
change ((pairing (exterior_power_map f (m+m) x) (eta m) =
    m`!%:R * exterior_norm h2 hBR x) <->
  (m`!%:R : R)^-1 * pairing (exterior_power_map f (m+m) x) (eta m) =
    exterior_norm h2 hBR x).
have hf : (m`!%:R : R) != 0 by rewrite pnatr_eq0 -lt0n fact_gt0.
split.
- by move=> ->; rewrite mulrA mulVf // mul1r.
move=> hE.
have hScaled := congr1 (fun q : R => (m`!%:R : R) * q) hE.
by move: hScaled; rewrite mulrA mulfV // mul1r.
Qed.
End HolomorphicWirtingerReal.
