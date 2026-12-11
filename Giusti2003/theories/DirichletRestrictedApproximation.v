(** Giusti (2003), section 10.4, equation (10.61). The
    approximating gradients of the zero-trace tests can be
    evaluated on the whole space or on the Dirichlet domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm Hom CurrentMapDifferential EllipticSystemForms EllipticTestExtension
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasurableFunctionUP MeasurableAlmostModification
  PartialFunctionBasic SummableRealFunctionUP AdmissibleDeformationRectifiableRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletRestrictedApproximation.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation HT := (inner_metric_space (@euclidean_hom_inner_productP R m k)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation d S f := (@current_map_differential R m k S f).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma giusti_10_61_restricted_gradient_approximation (theta : X -> Y) (F : X -> H) b :
  is_elliptic_system_test U theta ->
  M (fun x => d setT theta x-F x) -> I (fun x => (NH (d setT theta x-F x))^+2) b ->
  M (fun x => d U theta x-F x) /\ I (fun x => (NH (d U theta x-F x))^+2) b.
Proof.
move=> hTheta hM hI.
have [hOn _] := @elliptic_test_restricted_gradient R m k U theta hTheta.
have hInside := @measure_restrict_almost_everywhere_set R E Leb hLeb U.
split.
- apply: (@measurable_function_almost_equal R E HT mu hm _ _ hM).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hInside)=> x hx.
  exists (d U theta x-F x); split; last by [].
  by change (d setT theta x-F x=d U theta x-F x); rewrite (@hOn x hx).
apply: (@measure_integral_almost_equal R E mu hm _ _ _ hI).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hInside)=> x hx.
exists ((NH (d U theta x-F x))^+2)%:E; rewrite !real_total_integrand_graph.
by rewrite (@hOn x hx).
Qed.
End DirichletRestrictedApproximation.
