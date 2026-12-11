(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.4 (mr:push:measure): the Radon measure over R^d associated with a
    monotone Daniell integral on K(R^d). First layer of the encapsulation
    of CONVENTIONS.md: the characteristic property and its uniqueness.
    Sources: Federer 2.5.6, p. 97, 2.5.13, p. 106, and 2.5.14,
    pp. 107–108. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness FunctionLatticeUP
  CompactSupportFunctionUP MeasureUP RadonMeasureUP RealIntegralFunctionalUP
  RadonPositiveCompactUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DaniellRadonUP.
Variables (R : realType) (d : nat).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation NT := (real_norm_metric_space hN).
Local Notation K := (@compactly_supported_continuous_functions R NT).

(** Source for [is_hsys_daniell_radon]: Kolasiński (2026), 3.4, and
    Federer 2.5.14, p. 107: φ is a Radon measure over R^d with
    A(f) = ∫ f dφ for f ∈ K(R^d). *)
Definition is_hsys_daniell_radon (A : (NT -> R) -> R)
    (phi : set NT -> \bar R) :=
  [/\ is_measure phi, is_radon_measure phi &
    is_real_integral_functional phi K A].

(** Source for [hsys_daniell_radon_unique]: Federer 2.5.14, p. 107,
    and 2.2.5, pp. 62–63: two Radon measures representing A on K(R^d)
    agree on all sets ([radon_positive_compact_integral_unique]); hence
    the measure μ_ρ of Kolasiński (2026), 3.4, is determined by the
    functional μ_ρ. *)
Theorem hsys_daniell_radon_unique (A : (NT -> R) -> R)
    (phi psi : set NT -> \bar R) :
  is_hsys_daniell_radon A phi -> is_hsys_daniell_radon A psi -> phi = psi.
Proof.
move=> [hm hr hF] [hn hs hG]; apply: funext => B.
apply: (radon_positive_compact_integral_unique hm hn hr hs (F := A)).
  by move=> f hf; exact: hF f hf.1.
by move=> f hf; exact: hG f hf.1.
Qed.

End DaniellRadonUP.
