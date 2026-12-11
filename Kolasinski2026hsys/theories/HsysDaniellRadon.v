(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.4 (mr:push:measure): the Radon measure over R^d associated with a
    monotone Daniell integral A on K(R^d). Public layer of the
    encapsulation of CONVENTIONS.md, built on the sealed module of
    HsysDaniellRadonSealed.v. Source: Federer 2.5.14, pp. 107–108. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness
  CompactSupportFunctionUP MonotoneDaniellIntegralUP MeasureUP
  RadonMeasureUP RealIntegralFunctionalUP.
From Kolasinski2026 Require Import HsysDaniellRadonUP HsysDaniellRadonSealed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DaniellRadon.
Variables (R : realType) (d : nat).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation NT := (real_norm_metric_space hN).
Local Notation K := (@compactly_supported_continuous_functions R NT).
Variable A : (NT -> R) -> R.
Hypothesis hA : is_monotone_daniell_integral K A.

(** Source for [hsys_daniell_radon]: Kolasiński (2026), 3.4: the Radon
    measure over R^d associated with the monotone Daniell integral A,
    Federer 2.5.14, p. 107. *)
Definition hsys_daniell_radon : set NT -> \bar R :=
  @HsysDaniellRadon.value R d A hA.

(** Source for [hsys_daniell_radon_laws]: Federer 2.5.14, p. 107: the
    measure is Radon and A(f) = ∫ f dφ for f ∈ K(R^d). *)
Lemma hsys_daniell_radon_laws : is_hsys_daniell_radon A hsys_daniell_radon.
Proof. exact: HsysDaniellRadon.laws. Qed.

(** Source for [hsys_daniell_radon_is_measure]: Federer 2.5.14, p. 107. *)
Lemma hsys_daniell_radon_is_measure : is_measure hsys_daniell_radon.
Proof. by case: hsys_daniell_radon_laws. Qed.

(** Source for [hsys_daniell_radon_radon]: Federer 2.5.14, p. 107. *)
Lemma hsys_daniell_radon_radon : is_radon_measure hsys_daniell_radon.
Proof. by case: hsys_daniell_radon_laws. Qed.

(** Source for [hsys_daniell_radon_integral]: Federer 2.5.14, p. 107:
    A(f) = ∫ f dφ for f ∈ K(R^d). *)
Lemma hsys_daniell_radon_integral :
  is_real_integral_functional hsys_daniell_radon K A.
Proof. by case: hsys_daniell_radon_laws. Qed.

(** Source for [hsys_daniell_radon_eq]: Federer 2.5.14, p. 107, and
    2.2.5, pp. 62–63: every Radon measure representing A on K(R^d) is
    the measure [hsys_daniell_radon]. *)
Lemma hsys_daniell_radon_eq (phi : set NT -> \bar R) :
  is_hsys_daniell_radon A phi -> phi = hsys_daniell_radon.
Proof.
by move=> hphi; exact: hsys_daniell_radon_unique hphi hsys_daniell_radon_laws.
Qed.

End DaniellRadon.
