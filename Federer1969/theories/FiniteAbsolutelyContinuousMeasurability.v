(** Federer (1969), 4.1.28, p. 386:
    the finite carrier measure is
    absolutely continuous with respect to
    the actual variation. Completed measurability
    therefore transfers to that carrier.
    Apply the preceding Borel-version theorem
    2.3.6, p. 77, and the
    original null-modification law of 2.3.2. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureSplit
  RealNormUP NormMetric VectorDaniellHypotheses
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureAbsoluteContinuity
  BorelRegularMeasureUP MeasurableFunctionUP MeasurableAlmostModification
  CountablyMeasurableUP CountablyMeasurableBasic LusinBorelVersion.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [finite_absolutely_continuous_norm_measurable]:
    completed field measurability in (5)
    implies (4), 4.1.28, p. 386.
    The original field is retained;
    its Borel representative is only
    an internal proof of measurability. *)
Theorem finite_absolutely_continuous_norm_measurable (R:realType)
    (X:metricType R) (Y:lmodType R) (NY:Y->R) (hNY:is_real_norm NY)
    (mu nu:set X->\bar R) (f:X->Y):
  is_measure mu->is_borel_regular_measure mu->
  is_measure nu->is_borel_regular_measure nu->(nu setT < +oo)%E->
  is_absolutely_continuous_measure mu nu->is_separable_normed_space hNY->
  is_measure_measurable_function nu
    (partial_function_total (fun x=>(f x:real_norm_metric_space hNY)))->
  is_measure_measurable_function mu
    (partial_function_total (fun x=>(f x:real_norm_metric_space hNY))).
Proof.
move=>hMu hMuBorel hNu hNuBorel hNuFinite hAC [C [hCount hDense]] hF.
have hFiniteCover:measure_countably_measurable nu setT.
  exact:(finite_measurable_set_countably_measurable (measure_measurable_whole hNu) hNuFinite).
have[z [hZ hAgree]]:=@lusin_borel_version_metric R X
  (real_norm_metric_space hNY) nu hNu hNuBorel C
  (partial_function_total (fun x=>(f x:real_norm_metric_space hNY))) 0%R
  hCount hDense hF hFiniteCover.
have hZMu:is_measure_measurable_function mu (partial_function_total z).
  constructor.
  - rewrite partial_function_total_domain;exact:measure_almost_everywhere_true hMu.
  - move=>A hA;rewrite partial_function_total_preimage.
    exact:(@borel_regular_borel_measurable R X mu hMu hMuBorel _ (hZ A hA)).
have hAlmost:measure_almost_equal mu
    (partial_function_total (fun x=>(f x:real_norm_metric_space hNY)))
    (partial_function_total z).
  exact:(hAC _ hAgree).
exact:(measurable_function_almost_equal hMu hZMu (measure_almost_equal_sym hAlmost)).
Qed.
