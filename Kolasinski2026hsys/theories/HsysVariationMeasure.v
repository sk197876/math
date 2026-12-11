(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.2 (mr:push): public interface of the variation measure ‖T‖ of a
    linear functional T on K(R^d, W) with ‖T‖(f) < ∞ for f ∈ K(R^d)^+,
    and the assertions 3.2(1) and 3.2(2). Fourth layer of the
    encapsulation of CONVENTIONS.md.

    3.2(1): there is a ‖T‖ measurable map η with values in Hom(W, R) such
    that ‖η(y)‖ = 1 for ‖T‖ almost all y and
    T(ξ) = ∫ η(y)(ξ(y)) d‖T‖ y for ξ ∈ K(R^d, W). The map η is Federer's
    normalised density of 2.5.12, p. 103, with values in the dual space
    W* = Hom(W, R) of continuous linear maps, normed by the dual norm
    ‖α‖ = sup{α(w) : |w| = 1} ([dual_norm]), and measurable for the weak
    topology of W* ([weak_dual_space]); for finite dimensional W these
    are Hom(W, R), its operator norm and its topology.

    3.2(2): |T(ξ)| <= ∫ |ξ| d‖T‖ for ξ ∈ K(R^d, W), and ‖T‖(R^d) is the
    supremum of T(ξ) over ξ ∈ K(R^d, W) with |ξ| <= 1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  HilbertFormCompactness LinearBasis FiniteNormMetricPolish
  PartialFunctionUP PartialFunctionBasic FunctionLatticeUP
  CompactSupportFunctionUP VectorDaniellHypotheses
  VectorDaniellRepresentationUP VectorDaniellNormalisationUP MeasureUP
  MeasureAlmostUP MeasurableFunctionUP MeasureIntegralUP
  SummableRealFunctionUP RadonMeasureUP RealIntegralFunctionalUP
  ExtendedSupremumUP RadonVectorRepresentation.
From Kolasinski2026 Require Import HsysCompactMaps HsysVariationMeasureUP
  HsysVariationMeasureSealed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section VariationMeasure.
Variable R : realType.
Variable d : nat.
Local Notation X := (R_n R d).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation NT := (real_norm_metric_space hN).
Variable W : lmodType R.
Variable NW : W -> R.
Hypothesis hNW : is_real_norm NW.
Local Notation Q := (hsys_compact_maps hNW).
Variable T : (X -> W) -> R.
Hypothesis hT : hsys_variation_hypotheses hNW T.

(** Source for [hsys_variation_measure]: Kolasiński (2026), 3.2, the
    variation measure ‖T‖, the Radon measure over R^d associated with
    the monotone Daniell integral ‖T‖ on K(R^d)^+ (Federer 2.5.14,
    p. 107, and 4.1.5, p. 349). *)
Definition hsys_variation_measure : set NT -> \bar R :=
  HsysVariationMeasure.value hT.

(** Source for [hsys_variation_measure_laws]: Kolasiński (2026), 3.2:
    ‖T‖ is a Radon measure over R^d and ‖T‖(f) = ∫ f d‖T‖ for
    f ∈ K(R^d)^+. *)
Lemma hsys_variation_measure_laws :
  is_hsys_variation_measure hNW T hsys_variation_measure.
Proof. exact: HsysVariationMeasure.laws. Qed.

(** Source for [hsys_variation_measure_is_measure]: Kolasiński (2026),
    3.2, ‖T‖ is a measure. *)
Lemma hsys_variation_measure_is_measure : is_measure hsys_variation_measure.
Proof. by case: hsys_variation_measure_laws. Qed.

(** Source for [hsys_variation_measure_radon]: Kolasiński (2026), 3.2,
    ‖T‖ is a Radon measure over R^d. *)
Lemma hsys_variation_measure_radon : is_radon_measure hsys_variation_measure.
Proof. by case: hsys_variation_measure_laws. Qed.

(** Source for [hsys_variation_measure_integral]: Kolasiński (2026),
    3.2: ‖T‖(f) = ∫ f d‖T‖ for f ∈ K(R^d)^+. *)
Lemma hsys_variation_measure_integral (f : X -> R) :
  positive_function_lattice (@compactly_supported_continuous_functions R NT)
    f ->
  is_measure_integral hsys_variation_measure (real_total_integrand f)
    (hsys_variation_integral hNW T f)%:E.
Proof. by case: hsys_variation_measure_laws => _ _; apply. Qed.

(** Source for [hsys_variation_measure_eq]: Kolasiński (2026), 3.2,
    uniqueness of ‖T‖: every Radon measure with the characteristic
    property equals ‖T‖ (Federer 2.5.14, p. 107). *)
Lemma hsys_variation_measure_eq (phi : set NT -> \bar R) :
  is_hsys_variation_measure hNW T phi -> phi = hsys_variation_measure.
Proof.
move=> hphi.
exact: hsys_variation_measure_unique hphi hsys_variation_measure_laws.
Qed.

(** Source for [hsys_3_2_2]: Kolasiński (2026), 3.2(2):
    |T(ξ)| <= ∫ |ξ| d‖T‖ for ξ ∈ K(R^d, W), the integral existing, and
    ‖T‖(R^d) = sup{T(ξ) : ξ ∈ K(R^d, W), |ξ(y)| <= 1 for y ∈ R^d}, the
    supremum taken in the extended real numbers. *)
Theorem hsys_3_2_2 :
  (forall xi, Q xi ->
    exists b : R,
      is_measure_integral hsys_variation_measure
        (real_total_integrand (fun y => NW (xi y))) b%:E /\ `|T xi| <= b) /\
  is_extended_supremum
    [set T xi | xi in Q `&` [set xi | forall y, NW (xi y) <= 1]]
    (hsys_variation_measure setT).
Proof.
split.
  move=> xi hxi.
  have [hI hle] := hsys_3_2_2_bound hT hsys_variation_measure_laws hxi.
  by exists (hsys_variation_integral hNW T (fun y => NW (xi y))).
have h := hsys_3_2_2_total hT hsys_variation_measure_laws.
exact: h.
Qed.

Variable k : nat.
Variable e : 'I_k -> W.
Hypothesis he : is_basis e.

(** Source for [hsys_3_2_1]: Kolasiński (2026), 3.2(1), for a finite
    dimensional normed space W: there is a ‖T‖ measurable map η with
    values in W* = Hom(W, R) such that ‖η(y)‖ = 1 for ‖T‖ almost all y
    and T(ξ) = ∫ η(y)(ξ(y)) d‖T‖ y for ξ ∈ K(R^d, W). Federer 2.5.12,
    p. 103, in the form of 2.5.14, p. 108
    ([radon_vector_representation]); W is separable since it is finite
    dimensional ([finite_norm_metric_separable]). *)
Theorem hsys_3_2_1 :
  exists eta : NT -> weak_dual_space hNW,
    [/\ is_measure_measurable_function hsys_variation_measure
          (partial_function_total eta),
        measure_almost_everywhere hsys_variation_measure
          [set y | dual_norm NW (val (eta y)) = 1] &
        forall xi, Q xi ->
          is_measure_integral hsys_variation_measure
            (real_total_integrand (fun y => val (eta y) (xi y))) (T xi)%:E].
Proof.
have [hm hr hrep] := hsys_variation_measure_laws.
have hsep : is_separable_normed_space hNW.
  exact: (finite_norm_metric_separable hNW he).
have [eta heta] := @radon_vector_representation R NT W NW hNW hsep Q T
  (hsys_compact_maps_space d hNW) (hsys_compact_maps_module d hNW)
  (hsys_variation_order_bounded hT) _ hm hr hrep.
exists eta; split.
- exact: (vector_daniell_density_measurable
    (normalised_vector_density_laws heta)).
- exact: (normalised_vector_density_unit_norm heta).
- exact: (vector_daniell_density_integral
    (normalised_vector_density_laws heta)).
Qed.

End VariationMeasure.
