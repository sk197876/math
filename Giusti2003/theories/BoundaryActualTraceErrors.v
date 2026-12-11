(** Giusti (2003), Theorem 10.5, p. 354. Measurable actual
    values and gradients give measurable approximation errors,
    so the recovered compact approximants can be used again. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormMetric NormMetricScaleContinuity Hom CurrentMapDifferential
  EllipticSystemForms MeasureUP MeasureRestriction PartialFunctionBasic MeasurableFunctionUP
  MeasurablePostcomposition MeasurableTotalBasic BorelFunctionBasic SeparableTargetNormedMeasurability
  MeasurableTotalNormedArithmetic MeasurableNormedFunctionUP VectorDaniellHypotheses.
From Giusti2003 Require Import BoundarySmoothTestMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryActualTraceErrors.
Variables (R : realType) (S : choiceType) (V : lmodType R).
Variable dot : V -> V -> R.
Hypothesis hV : is_inner_product dot.
Local Notation G := (inner_norm_real_norm hV).
Local Notation T := (inner_metric_space hV).
Local Notation W := (real_norm_metric_space G).
Variable mu : set S -> \bar R.
Hypotheses (hm : is_measure mu) (hSep : is_separable_normed_space G).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : S -> T))).

Lemma giusti_10_5_actual_field_difference_measurable (f g : S -> V) :
  M T f -> M T g -> M T (fun x => f x-g x).
Proof.
move=> hf hg.
have hTN : continuous (fun p : T => (p : W)).
  apply: (@metric_fixed_lipschitz_continuous R T W _ 1 ler01)=> p q.
  by rewrite inner_metric_distanceE real_norm_metric_distanceE mul1r.
have hNT : continuous (fun p : W => (p : T)).
  apply: (@metric_fixed_lipschitz_continuous R W T _ 1 ler01)=> p q.
  by rewrite inner_metric_distanceE real_norm_metric_distanceE mul1r.
have hLift (u : S -> V) : M T u -> is_measurable_normed_function mu (partial_function_total (u : S -> W)).
  move=> hU.
  have [C [hC hCD]] := hSep.
  apply: (@separable_target_measurable_normed R S V _ G C mu hm _ hC hCD).
  exact: (@measurable_total_borel_postcomposition R S T W mu hm u _ hU (continuous_borel_function hTN)).
have hn := @measurable_normed_total_scale R S V _ G mu hm (-1) g (hLift g hg).
have [hSum _] := @measurable_normed_total_add R S V _ G mu hm f (fun x => (-1)*:g x) (hLift f hf) hn.
have e : (fun x => f x+(-1)*:g x) = fun x => f x-g x by apply: funext=> x; rewrite scaleN1r.
rewrite e in hSum.
exact: (@measurable_total_borel_postcomposition R S W T mu hm _ _ hSum (continuous_borel_function hNT)).
Qed.
End BoundaryActualTraceErrors.

Section BoundarySmoothTraceErrors.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation D f := (@current_map_differential R m k setT f).

Theorem giusti_10_5_smooth_trace_errors_measurable (u : X -> Y) (F : X -> H) (theta : X -> Y) :
  is_separable_normed_space (inner_norm_real_norm hY) ->
  is_separable_normed_space (inner_norm_real_norm hH) ->
  is_elliptic_system_test U theta -> M YT u -> M HT F ->
  M YT (fun x => theta x-u x) /\ M HT (fun x => D theta x-F x).
Proof.
move=> hSepY hSepH hTheta hu hF.
have [[a [hY0 _]] [b [hH0 _]]] := @giusti_10_3_smooth_test_quadratic_moments R m k U theta hTheta.
split.
- exact: (@giusti_10_5_actual_field_difference_measurable R E Y _ hY mu hm hSepY theta u hY0 hu).
exact: (@giusti_10_5_actual_field_difference_measurable R E H _ hH mu hm hSepH (D theta) F hH0 hF).
Qed.
End BoundarySmoothTraceErrors.
