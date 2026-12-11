(** Federer (1969), 4.1.31(2), p. 390:
    scalar normalizations of the original
    weakly measurable current densities stay
    measurable. Reuse the actual finite-dimensional
    weak/mass topology adapters of 4.1.7,
    pp. 357–358, and scalar continuity. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormMetricScaleContinuity
  GrassmannAbbreviations ExteriorGrading CurrentCoefficientNorms
  CurrentMultivectorDual CurrentDensityNormMeasurable OpenFamilyTopologyMathcomp
  PartialFunctionBasic MeasureUP MeasurableFunctionUP MeasurableTotalBasic BorelFunctionBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [current_weak_density_scale_measurable]: the
    bounded-density overlap comparison in
    4.1.31(2), p. 390, preserves
    the actual weak density and its
    original total domain under scalar
    multiplication. No target separability is added. *)
Theorem current_weak_density_scale_measurable (R : realType)
    (h2 : (1+1 : R) != 0) n m (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (xi : X -> exterior_power (R_n R n) m) (c : R) :
  is_measure_measurable_function mu
    (partial_function_total (fun x => (xi x : open_family_topological_space
      (@current_multivector_weak_laws R n m).1))) ->
  is_measure_measurable_function mu
    (partial_function_total (fun x => (c*:xi x : open_family_topological_space
      (@current_multivector_weak_laws R n m).1))).
Proof.
move=> hXi.
pose V := exterior_power (R_n R n) m.
pose VN := @current_vector_mass R h2 n m.
pose hVN := @current_vector_mass_real_norm R h2 n m.
pose VT := real_norm_metric_space hVN.
have hNorm := @current_density_mass_topology_measurable R h2 n m X mu hm xi hXi.
have hScale := @real_norm_metric_scale_continuous R V VN hVN c.
have hScaled := @measurable_total_borel_postcomposition R X VT VT mu hm
  (fun x => (xi x : VT)) (fun v => (c*:v : VT)) hNorm (continuous_borel_function hScale).
exact: (@current_density_weak_topology_measurable R h2 n m X mu hm
  (fun x => c*:xi x) hScaled).
Qed.
