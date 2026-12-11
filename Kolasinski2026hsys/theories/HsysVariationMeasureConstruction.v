(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.2 (mr:push): existence of the variation measure ‖T‖. Second layer
    of the encapsulation of CONVENTIONS.md; later files use
    HsysVariationMeasure.v. Federer 2.5.12, p. 103, in the form for
    L = K(X) of the last paragraph of 2.5.14, p. 108, with R^d, K(R^d, W),
    W and its norm in place of X, Ω, E and ν, as in 4.1.5, p. 349
    ([compact_vector_variation_radon_measure]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  HilbertFormCompactness FiniteNormEquivalence FunctionLatticeUP
  CompactSupportFunctionUP VectorDaniellHypotheses MeasureUP RadonMeasureUP
  RealIntegralFunctionalUP CompactVectorVariationRadon.
From Kolasinski2026 Require Import HsysCompactMaps HsysVariationMeasureUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section VariationMeasureConstruction.
Variable R : realType.
Variable d : nat.
Local Notation X := (R_n R d).
Local Notation N := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation NT := (real_norm_metric_space hN).
Variable W : lmodType R.
Variable NW : W -> R.
Hypothesis hNW : is_real_norm NW.

(** Source for [hsys_variation_measure_exists]: Kolasiński (2026), 3.2:
    under the hypotheses of 3.2, ‖T‖ is a monotone Daniell integral on
    K(R^d)^+ and the associated Radon measure exists; Federer 2.5.12,
    p. 103, 2.5.14, pp. 107–108, and 4.1.5, p. 349. R^d is a locally
    compact Hausdorff space ([finite_norm_locally_compact],
    [metric_hausdorff]). *)
Theorem hsys_variation_measure_exists (T : (X -> W) -> R) :
  hsys_variation_hypotheses hNW T ->
  exists phi : set NT -> \bar R, is_hsys_variation_measure hNW T phi.
Proof.
move=> hT.
have hLC := @finite_norm_locally_compact R X d (@coordinate_basis R d)
  (@coordinate_basisP R d) N hN.
have [phi [hm [hr hrep]]] := @compact_vector_variation_radon_measure R NT W NW
  hNW (hsys_compact_maps hNW) T (@metric_hausdorff R NT) hLC
  (hsys_compact_maps_space d hNW) (hsys_compact_maps_module d hNW)
  (hsys_variation_order_bounded hT).
by exists phi; split.
Qed.

End VariationMeasureConstruction.
