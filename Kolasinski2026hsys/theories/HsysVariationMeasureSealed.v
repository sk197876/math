(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.2 (mr:push): the opaque variation measure ‖T‖. Third layer of the
    encapsulation of CONVENTIONS.md: the signature exposes only the
    measure and its characteristic property; the witness of
    HsysVariationMeasureConstruction.v stays private. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness.
From Kolasinski2026 Require Import HsysVariationMeasureUP
  HsysVariationMeasureConstruction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Type HsysVariationMeasureSignature.
(** Source for [value]: the variation measure ‖T‖ of Kolasiński (2026),
    3.2, a Radon measure over R^d, for T satisfying the hypotheses of
    3.2. *)
Parameter value : forall (R : realType) (d : nat) (W : lmodType R)
  (NW : W -> R) (hNW : is_real_norm NW) (T : (R_n R d -> W) -> R),
  hsys_variation_hypotheses hNW T ->
  set (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R d))) -> \bar R.
(** Source for [laws]: ‖T‖ is a Radon measure with ∫ f d‖T‖ = ‖T‖(f)
    for f ∈ K(R^d)^+, Kolasiński (2026), 3.2, and Federer 2.5.14,
    p. 107. *)
Parameter laws : forall (R : realType) (d : nat) (W : lmodType R)
  (NW : W -> R) (hNW : is_real_norm NW) (T : (R_n R d -> W) -> R)
  (hT : hsys_variation_hypotheses hNW T),
  is_hsys_variation_measure hNW T (@value R d W NW hNW T hT).
End HsysVariationMeasureSignature.

Module HsysVariationMeasure : HsysVariationMeasureSignature.
(** Source for [value]: private choice of the Radon measure of
    [hsys_variation_measure_exists], Kolasiński (2026), 3.2. *)
Definition value (R : realType) (d : nat) (W : lmodType R)
    (NW : W -> R) (hNW : is_real_norm NW) (T : (R_n R d -> W) -> R)
    (hT : hsys_variation_hypotheses hNW T) :
    set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R d))) -> \bar R :=
  sval (constructive_indefinite_description
    (hsys_variation_measure_exists hT)).
(** Source for [laws]: the chosen measure has the characteristic
    property, Kolasiński (2026), 3.2. *)
Lemma laws (R : realType) (d : nat) (W : lmodType R)
    (NW : W -> R) (hNW : is_real_norm NW) (T : (R_n R d -> W) -> R)
    (hT : hsys_variation_hypotheses hNW T) :
  is_hsys_variation_measure hNW T (@value R d W NW hNW T hT).
Proof.
exact: (svalP (constructive_indefinite_description
  (hsys_variation_measure_exists hT))).
Qed.
End HsysVariationMeasure.
