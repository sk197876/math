(** Giusti (2003), section 10.2, proof of (10.39). The
    difference of two flat zero-trace fields carries the
    corresponding difference of their smooth approximants. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom HomSpaceNormTopology FiniteNormMetricPolish VectorDaniellHypotheses
  NormDifferentialUP NormDifferentialSubtraction CurrentMapDifferential
  NormRegularity NormRegularityOperations EllipticSystemForms EllipticTestExtension
  SymmetricForms Bilinear MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  ExtendedRealOrderLimit SummableRealFunctionUP SummableRealArithmetic
  MeasurableFunctionUP PartialFunctionBasic.
From Giusti2003 Require Import BoundaryTangentialDerivativeIteration.
From Federer Require Import LatticeL1ApproximationLaws.
From Giusti2003 Require Import BoundaryMatchingTraceSubtraction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFlatTraceSubtraction.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation MY f a := (M YT f /\ I (fun x => (NY (f x))^+2) a).
Local Notation MH f a := (M HT f /\ I (fun x => (NH (f x))^+2) a).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Local Notation Trace u F := (@giusti_10_32_flat_trace R n k u F).
Theorem giusti_10_39_flat_trace_subtraction (u v : X -> Y) (F G : X -> H) :
  Trace u F -> Trace v G -> Trace (fun x => u x-v x) (fun x => F x-G x).
Proof.
move=> hu hv.
pose A := (0 : S_m H R^o 2).
have hEq phi : is_elliptic_system_test (half `&` (setT : set E)) phi -> exists d : R,
    I (fun x => elliptic_form_value A (F x) (D phi x)) d /\
    I (fun x => elliptic_form_value A (G x) (D phi x)) d.
  move=> _; exists (0:R); split.
  - apply: (measure_integral_graph_equivalent _ (@real_total_zero_integral R E mu hm))=> x z.
    by rewrite !real_total_integrand_graph.
  apply: (measure_integral_graph_equivalent _ (@real_total_zero_integral R E mu hm))=> x z.
  by rewrite !real_total_integrand_graph.
exact: (@giusti_10_32_matching_trace_subtraction R n k A (fun _ => setT) 0%N u v F G hEq hu hv).2.
Qed.
End BoundaryFlatTraceSubtraction.
