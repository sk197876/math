(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    Integrate the linear differentials of the parameterised
    coefficient as operators. Bounded evaluation commutes
    with the actual vector integral, giving the differential
    used in the averaged Taylor estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology cardinality set_interval.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormBoundedLinearTopology CompleteMetricUP
  LebesgueScalarMeasure EuclideanLebesgueBoxes MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction
  MeasurableFunctionUP MeasurableTotalBasic BorelFunctionUP BorelFunctionBasic PartialFunctionUP PartialFunctionBasic
  MeasureVectorIntegralUP TotalVectorIntegralLinearImage.
From MK2 Require Import DecayJetIntegralDifferential DecayJetIntervalAverage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetOperatorAverage.
Variables (R : realType) (X Y : lmodType R) (NX : X -> R) (NY : Y -> R) (hNY : is_real_norm NY).
Local Notation H := (Hom X Y).
Variables (NH : H -> R) (hNH : is_real_norm NH).
Local Notation T := (real_norm_metric_space hNH).
Local Notation W := (real_norm_metric_space hNY).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation measure_Leb := (lebesgue_scalar_is_measure R).
Local Notation I := (`[0,1]%classic : set R).
Local Notation mu := (measure_restrict Leb I).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb I).
Local Notation vec f := (partial_function_total (fun t : R => (f t : W))).
Local Notation oper f := (partial_function_total (fun t : R => (f t : T))).
Variables (U : set X) (x : X) (P : X -> R -> Y) (DP : R -> H) (B : X -> Y) (C : R).

Theorem mk2_10_5_average_of_bounded_operators (A : set T) (D : set W) :
  is_complete_metric_space [the metricType R of T] -> countable A -> dense A ->
  is_complete_metric_space [the metricType R of W] -> countable D -> dense D ->
  (forall (L : H) h, NY (L h) <= NH L*NX h) -> (forall h, 0 <= NX h) ->
  U x -> norm_domain_interior NX U x -> 0 <= C ->
  is_measure_measurable_function Leb (oper DP) -> (forall t, I t -> NH (DP t) <= C) ->
  (forall y, U y -> is_measure_vector_integral mu (vec (P y)) (B y)) ->
  (forall e, 0 < e -> exists d, 0 < d /\ forall h, U (x+h) -> NX h < d ->
    measure_almost_everywhere mu [set t | NY (P (x+h) t-P x t-DP t h) <= e*NX h]) ->
  exists DB : H, is_measure_vector_integral mu (oper DP) DB /\ NH DB <= C /\ has_norm_differential NX NY U B x DB.
Proof.
move=> complete_H count_A dense_A complete_Y count_D dense_D evaluate NX0 Ux interior C0 measurable_DP cap averages remainder.
have [DB [integral_DB bound_DB]] := @mk2_10_5_unit_interval_average R H NH hNH A DP C
  complete_H count_A dense_A measurable_DP C0 cap.
have mass : mu setT=(1:R)%:E by rewrite /measure_restrict setIT lebesgue_scalar_segment ?ler01 // subr0.
have on_I := @measure_restrict_almost_everywhere_set R R Leb measure_Leb I.
have bound h t : I t -> NY (DP t h) <= C*NX h.
  move=> ht; exact: le_trans (evaluate (DP t) h) (@ler_wpM2r R (NX h) (NX0 h) _ _ (cap t ht)).
have evaluated h : is_measure_vector_integral mu (vec (fun t => DP t h)) (DB h).
  pose ev : Hom H Y := @HomMap R H Y (fun L : H => L h)
    (ltac:(by apply/asboolP=> c L M; rewrite hom_addE hom_scaleE)).
  have ev_bounded : norm_bounded_linear NH NY ev.
    exists (NX h); split=> // L.
    change (is_true (NY (L h) <= NX h*NH L)).
    by rewrite mulrC; exact: evaluate L h.
  have ev_cont := @norm_bounded_linear_continuous R H Y NH NY hNH hNY ev ev_bounded.
  have ev_borel : @is_borel_function T W (fun L : T => (ev L : W)) := continuous_borel_function ev_cont.
  have measured := @measurable_total_borel_postcomposition R R T W Leb measure_Leb
    (fun t => (DP t : T)) (fun L : T => (ev L : W)) measurable_DP ev_borel.
  have [y [integral_y _]] := @mk2_10_5_unit_interval_average R Y NY hNY D (fun t => DP t h) (C*NX h)
    complete_Y count_D dense_D measured (mulr_ge0 C0 (NX0 h)) (bound h).
  exact: (@total_vector_integral_linear_image R R H Y NH NY hNH hNY mu ev DP DB ev_bounded integral_y.1 integral_DB).
exists DB; split=> //; split=> //.
apply: (@mk2_10_5_average_differential R X Y R NX NY hNY mu U x P DP B DB C
  measure_mu mass Ux interior C0 averages evaluated _ remainder)=> h.
apply: (@measure_almost_everywhere_mono R R mu measure_mu _ _ _ on_I)=> t ht.
exact: bound h t ht.
Qed.

End DecayJetOperatorAverage.
