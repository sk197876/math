(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.4 (mr:push:measure): the opaque Radon measure associated with a
    monotone Daniell integral on K(R^d). Third layer of the encapsulation
    of CONVENTIONS.md: the signature exposes only the measure and its
    characteristic property; the witness of
    HsysDaniellRadonConstruction.v stays private. Source: Federer 2.5.14,
    pp. 107–108. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness
  CompactSupportFunctionUP MonotoneDaniellIntegralUP.
From Kolasinski2026 Require Import HsysDaniellRadonUP
  HsysDaniellRadonConstruction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module Type HsysDaniellRadonSignature.
(** Source for [value]: the Radon measure over R^d associated with a
    monotone Daniell integral A on K(R^d), Federer 2.5.14, p. 107, as in
    Kolasiński (2026), 3.4. *)
Parameter value : forall (R : realType) (d : nat)
  (A : (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R d)) -> R) -> R),
  is_monotone_daniell_integral
    (@compactly_supported_continuous_functions R (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R d)))) A ->
  set (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R d))) -> \bar R.
(** Source for [laws]: the measure is Radon and represents A on K(R^d),
    Federer 2.5.14, p. 107. *)
Parameter laws : forall (R : realType) (d : nat)
  (A : (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R d)) -> R) -> R)
  (hA : is_monotone_daniell_integral
    (@compactly_supported_continuous_functions R (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R d)))) A),
  is_hsys_daniell_radon A (@value R d A hA).
End HsysDaniellRadonSignature.

Module HsysDaniellRadon : HsysDaniellRadonSignature.
(** Source for [value]: private choice of the Radon measure of
    [hsys_daniell_radon_exists], Federer 2.5.14, p. 107. *)
Definition value (R : realType) (d : nat)
    (A : (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R d)) -> R) -> R)
    (hA : is_monotone_daniell_integral
      (@compactly_supported_continuous_functions R (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R d)))) A) :
    set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R d))) -> \bar R :=
  sval (constructive_indefinite_description (hsys_daniell_radon_exists hA)).
(** Source for [laws]: the chosen measure has the characteristic
    property, Federer 2.5.14, p. 107. *)
Lemma laws (R : realType) (d : nat)
    (A : (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R d)) -> R) -> R)
    (hA : is_monotone_daniell_integral
      (@compactly_supported_continuous_functions R (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R d)))) A) :
  is_hsys_daniell_radon A (@value R d A hA).
Proof.
exact: (svalP (constructive_indefinite_description
  (hsys_daniell_radon_exists hA))).
Qed.
End HsysDaniellRadon.
