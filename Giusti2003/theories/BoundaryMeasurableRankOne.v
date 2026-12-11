(** Giusti (2003), section 8.5, p. 284, and (10.8).
    The rank-one term involving the cutoff differential uses
    the products of its actual scalar entries. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormHigherCurveDerivativeUP RealMetricBackground EuclideanCoordinateTopology NormPowerScalar
  MeasureUP PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic BorelFunctionBasic
  TotalScalarLpUP ScalarRemainderMeasurability.
From Giusti2003 Require Import DirichletEuclideanMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryMeasurableRankOne.
Variables (R : realType) (E : choiceType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation YT := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation HT := (inner_metric_space (@euclidean_hom_inner_productP R m k)).
Local Notation RT := (real_line_metric R).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation M T f := (@is_measure_measurable_function R E [the topologicalType of T]
  mu (partial_function_total (f : E -> T))).
Local Notation e := (@coordinate_basis R m).
Variables (v : E -> Y) (J : E -> Hom X R^o).
Local Notation Z := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (v x)) (J x)).

Theorem giusti_10_1_measurable_cutoff_rank_one :
  M YT v -> (forall i : 'I_m, M RT (fun x => J x (e i))) -> M HT Z.
Proof.
move=> hv hJ.
apply: (@giusti_10_61_euclidean_gradient_measurable R E m k mu hm Z)=> -[i j].
have hV := @measurable_total_borel_postcomposition R E YT RT mu hm v (fun y => y j) hv
  (continuous_borel_function (@euclidean_coordinate_continuous R k j)).
have hEntry := @measurable_total_real_multiply R E mu hm _ _ (hJ i) hV.
have h := @measurable_total_borel_postcomposition R E RT ST mu hm _ _ hEntry
  (continuous_borel_function (@real_scalar_norm_identity_continuous R)).
have eZ : (fun x => Z x (e i) j) = fun x => J x (e i)*v x j.
  apply: funext=> x; rewrite hom_compE /scalar_coefficient_linear_map /=.
  change ((J x (e i) *: v x) j = J x (e i)*v x j).
  by rewrite !ffunE.
by rewrite eZ; exact: h.
Qed.
End BoundaryMeasurableRankOne.
