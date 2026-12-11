(** Giusti (2003), section 8.5, p. 284. The pulled-back gradient
    composes the original measurable gradient with the actual
    differential of the flattening map. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  NormMetricScaleContinuity Hom HomCompositionDeterminant EuclideanHomCompositionBound FiniteNormMetricPolish
  MeasureUP MeasurableFunctionUP PartialFunctionBasic MeasurableTotalBasic BorelFunctionBasic
  MeasurableBoundedBilinearProduct EllipticL2.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryMeasurableComposition.
Variables (R : realType) (E : choiceType) (a b c : nat).
Local Notation X := (R_n R a).
Local Notation Y := (R_n R b).
Local Notation Z := (R_n R c).
Local Notation A := (Hom Y Z).
Local Notation B := (Hom X Y).
Local Notation C := (Hom X Z).
Local Notation hA := (@euclidean_hom_inner_productP R b c).
Local Notation hB := (@euclidean_hom_inner_productP R a b).
Local Notation hC := (@euclidean_hom_inner_productP R a c).
Local Notation GA := (inner_norm_real_norm hA).
Local Notation GB := (inner_norm_real_norm hB).
Local Notation GC := (inner_norm_real_norm hC).
Local Notation TC := (real_norm_metric_space GC).
Local Notation HC := (inner_metric_space hC).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation M T f := (@is_measure_measurable_function R E [the topologicalType of T]
  mu (partial_function_total (f : E -> T))).

Theorem giusti_8_5_measurable_hilbert_composition (f : E -> A) (g : E -> B) :
  M (inner_metric_space hA) f -> M (inner_metric_space hB) g ->
  M HC (fun x => hom_comp (f x) (g x)).
Proof.
move=> hF hG.
have hBasisA := @hom_rank_one_baseP R Y Z b c
  (@coordinate_basis R b) (@coordinate_basisP R b) (@coordinate_basis R c) (@coordinate_basisP R c).
have hBasisB := @hom_rank_one_baseP R X Y a b
  (@coordinate_basis R a) (@coordinate_basisP R a) (@coordinate_basis R b) (@coordinate_basisP R b).
have hSepA := @finite_norm_metric_separable R A (inner_norm hA) GA _ _ hBasisA.
have hSepB := @finite_norm_metric_separable R B (inner_norm hB) GB _ _ hBasisB.
have h := @measurable_bounded_bilinear_product R E A B C (inner_norm hA) (inner_norm hB) (inner_norm hC)
  GA GB GC mu hm (@hom_comp R X Y Z) (@euclidean_composition_hilbert_bilinear R a b c)
  f g hSepA hSepB (elliptic_inner_norm_measurable hm hF) (elliptic_inner_norm_measurable hm hG).
have hId : continuous (fun p : TC => (p : HC)).
  apply: (@metric_fixed_lipschitz_continuous R TC HC _ 1 ler01)=> p q.
  by rewrite inner_metric_distanceE real_norm_metric_distanceE mul1r.
exact: (@measurable_total_borel_postcomposition R E TC HC mu hm _ _ h (continuous_borel_function hId)).
Qed.
End BoundaryMeasurableComposition.
