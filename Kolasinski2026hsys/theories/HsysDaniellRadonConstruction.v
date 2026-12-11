(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.4 (mr:push:measure): existence of the Radon measure associated with
    a monotone Daniell integral on K(R^d). Second layer of the
    encapsulation of CONVENTIONS.md; later files use HsysDaniellRadon.v.
    Source: Federer 2.5.14, pp. 107–108
    ([compact_support_radon_representation]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  HilbertFormCompactness FiniteNormEquivalence FunctionLatticeUP
  CompactSupportFunctionUP MonotoneDaniellIntegralUP MeasureUP
  RadonMeasureUP RealIntegralFunctionalUP CompactSupportRadonRepresentation.
From Kolasinski2026 Require Import HsysDaniellRadonUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DaniellRadonConstruction.
Variables (R : realType) (d : nat).
Local Notation X := (R_n R d).
Local Notation N := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation NT := (real_norm_metric_space hN).
Local Notation K := (@compactly_supported_continuous_functions R NT).

(** Source for [hsys_daniell_radon_exists]: Kolasiński (2026), 3.4:
    a monotone Daniell integral on K(R^d) is represented by a Radon
    measure, Federer 2.5.14, pp. 107–108; R^d is a locally compact
    Hausdorff space ([finite_norm_locally_compact], [metric_hausdorff]). *)
Theorem hsys_daniell_radon_exists (A : (NT -> R) -> R) :
  is_monotone_daniell_integral K A ->
  exists phi : set NT -> \bar R, is_hsys_daniell_radon A phi.
Proof.
move=> hA.
have hLC := @finite_norm_locally_compact R X d (@coordinate_basis R d)
  (@coordinate_basisP R d) N hN.
have [phi [hm [hr hrep]]] :=
  compact_support_radon_representation (@metric_hausdorff R NT) hLC hA.
by exists phi; split.
Qed.

End DaniellRadonConstruction.
