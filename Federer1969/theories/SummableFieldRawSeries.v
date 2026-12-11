(** Federer (1969), 4.1.28, p. 386:
    retain the same original L1 sum in
    the full raw summable-field carrier. Its
    total representative extends the partial limit
    of 2.4.12 and has the whole
    pointwise prefix limit almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP PartialFunctionLimitUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasurableNormedFunctionUP MeasureLpMembershipUP MeasureLpConvergence
  MeasureLpAlmostTarget NonnegativeSum FiniteIntegralNonnegativeSeries
  SummableFieldSealed SummableFieldLaws SummableFieldIntegral
  SummableFieldRepresentation SummableFieldPrefixMetric SummableFieldPointwiseSeries.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section FullRawSeries.
Variable R : realType.
Variable X : topologicalType.
Variable V : lmodType R.
Variable N : V -> R.
Variable hN : is_real_norm N.
Hypothesis hComplete : is_complete_metric_space (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Local Notation W := (@SummableField.space R X V N hN mu hMu).
Local Notation value := (@summable_field_value R X V N hN mu hMu).
Local Notation size := (@summable_field_size R X V N hN mu hMu).
Variable u : nat -> W.
Variable a : nat -> R.
Hypothesis hA : forall i, 0<=a i.
Hypothesis hFinite : (nonnegative_sum setT (fun i => (a i)%:E)< +oo)%E.
Hypothesis hBound : forall i, size (u i)<=a i.
Local Notation S := (fun k => \sum_(i<k) u i).

(** Source for [full_summable_field_raw_series]: the
    raw L1 limit keeps every defined value
    of the original partial sum, supporting
    the series argument of 4.1.28, p. 386.
    Neither a common compact carrier nor a
    quotient norm is used. *)
Theorem full_summable_field_raw_series :
  exists w : W,
    converges_in_lp_norm mu N 1
      (fun k => partial_function_total (value (S k)))
      (partial_function_total (value w)) /\
    measure_almost_everywhere mu [set x |
      (fun k => value (S k) x) @ \oo --> value w x /\
      (nonnegative_sum setT (fun i => (N (value (u i) x))%:E)< +oo)%E].
Proof.
have [eta [hEta [hLimit hPointwise]]] :=
  @full_summable_field_pointwise_series R X V N hN hComplete mu hMu
    u a hA hFinite hBound.
have [w [hExtension [_ [hEqual _]]]] :=
  @summable_partial_field_representative R X V N hN mu hMu eta
    hEta.2.1 hEta.2.2.1.
have hRawLimit := @converges_in_lp_norm_almost_target R X V N hN mu hMu 1
  (lexx 1) (fun k => partial_function_total (value (S k))) eta
  (partial_function_total (value w))
  (fun k => @summable_field_measurable R X V N hN mu hMu (S k))
  hEta.2.1 (@summable_field_measurable R X V N hN mu hMu w)
  hEqual hLimit.
have hNormFinite : measure_almost_everywhere mu [set x |
    (nonnegative_sum setT (fun i => (N (value (u i) x))%:E)< +oo)%E].
  have hOwnFinite : (nonnegative_sum setT (fun i => (size (u i))%:E)< +oo)%E.
    apply: le_lt_trans _ hFinite; apply: nonnegative_sum_mono=> i _.
    rewrite lee_fin; exact: hBound.
  exact: (@finite_integral_nonnegative_series_almost R X mu
    (fun i x => N (value (u i) x)) (fun i => size (u i)) hMu
    (fun i x => real_seminorm_nonnegative hN.1 _)
    (fun i => @summable_field_size_integral R X V N hN mu hMu (u i)) hOwnFinite).
exists w; split; first exact: hRawLimit.
apply: (measure_almost_everywhere_mono hMu _
  (measure_almost_everywhere_and hMu hPointwise hNormFinite))
  => x [[t [z [hT [hZ hCvg]]]] hNorm].
have hSame : t=(fun k => value (S k) x).
  apply: funext=> k; exact: esym (hT k).
have hW : value w x=z := hExtension x z hZ.
split; last exact: hNorm.
by rewrite -hSame hW.
Qed.
End FullRawSeries.
