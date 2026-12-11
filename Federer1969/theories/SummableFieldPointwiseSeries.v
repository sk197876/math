(** Federer (1969), 4.1.28, p. 386:
    summable full L1 fields have the same
    original partial L1 sum and almost-everywhere
    whole pointwise sum. Use completeness of
    2.4.12, p. 87, without imposing a
    common compact carrier on the summands. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionLimitUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasurableNormedFunctionUP MeasureLpMembershipUP MeasureLpCountableMeasurability
  MeasureLpConvergence MeasureLpCompleteness MeasureLpFiniteDifference
  NonnegativeSum RealSeminormSummablePrefixes SummableMetricIncrementLimit
  PartialFullLimitFromSubsequence FiniteIntegralNonnegativeSeries
  SummableFieldSealed SummableFieldLaws SummableFieldIntegral SummableFieldPrefixMetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section FullLoneSeries.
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

(** Source for [full_summable_field_prefix_cauchy]: the exact
    original L1 Cauchy bound for the finite
    integer-density prefixes, 4.1.28, p. 386. *)
Lemma full_summable_field_prefix_cauchy :
  cauchy_in_lp_norm mu N 1 (fun k => partial_function_total (value (S k))).
Proof.
move=> epsilon hEpsilon.
have [K hK] := @real_seminorm_prefix_cauchy R W size
  (@summable_field_size_seminorm R X V N hN mu hMu) u a hA hFinite hBound epsilon hEpsilon.
exists K=> i j hI hJ.
rewrite (@full_summable_field_distance R X V N hN mu hMu) lte_fin.
exact: hK i j hI hJ.
Qed.

(** Source for [full_summable_field_absolute_series]: every
    original coefficient prefix has a whole pointwise
    sum almost everywhere. No ambient finite measure,
    compact carrier or common compact bound is
    required, 4.1.28, p. 386. *)
Lemma full_summable_field_absolute_series :
  measure_almost_everywhere mu [set x | exists z : real_norm_metric_space hN,
    (fun k => value (S k) x) @ \oo --> z].
Proof.
have hOwnFinite : (nonnegative_sum setT (fun i => (size (u i))%:E)< +oo)%E.
  apply: le_lt_trans _ hFinite; apply: nonnegative_sum_mono=> i _.
  rewrite lee_fin; exact: hBound.
have hNormFinite := @finite_integral_nonnegative_series_almost R X mu
  (fun i x => N (value (u i) x)) (fun i => size (u i)) hMu
  (fun i x => real_seminorm_nonnegative hN.1 _)
  (fun i => @summable_field_size_integral R X V N hN mu hMu (u i)) hOwnFinite.
apply: (measure_almost_everywhere_mono hMu _ hNormFinite)=> x hX.
have hStep : forall k, (0<=k)%N ->
    ((mdist (value (S k.+1) x) (value (S k) x))%:E<=(N (value (u k) x))%:E)%E.
  move=> k _; rewrite real_norm_metric_distanceE /S big_ord_recr /=
    summable_field_value_add /= addrAC subrr add0r; exact: lexx.
have hPointNonnegative : forall i, (0<=(N (value (u i) x))%:E)%E.
  move=> i; rewrite lee_fin; exact: real_seminorm_nonnegative hN.1 _.
have [z [hLimit _]] := @summable_metric_increment_limit R (real_norm_metric_space hN) hComplete
  (fun k => value (S k) x) (fun i => (N (value (u i) x))%:E) 0
  hPointNonnegative hX hStep.
by exists z.
Qed.

(** Source for [full_summable_field_pointwise_series]: the original
    full L1 sum and whole pointwise sum
    in 4.1.28, p. 386, are one
    actual partial field. Its original partial domain
    is retained, and no quotient representative or
    common compact support is substituted. *)
Theorem full_summable_field_pointwise_series :
  exists eta : partial_function X (real_norm_metric_space hN),
    is_measure_lp_function mu 1%R eta /\
    converges_in_lp_norm mu N 1 (fun k => partial_function_total (value (S k))) eta /\
    measure_almost_everywhere mu (partial_function_limit_locus
      (fun k => partial_function_total (value (S k))) eta).
Proof.
pose F := fun k => partial_function_total (value (S k)).
have hF k := @summable_field_lone R X V N hN mu hMu (S k).
have [eta [s [hMeas [hStrict [hSub hLimit]]]]] :=
  @lp_norm_cauchy_complete R X V N hN hComplete mu hMu 1 F
    (lexx 1) (fun k => (hF k).2.1) full_summable_field_prefix_cauchy.
have hEtaFinite := @lp_norm_limit_finite R X V N hN mu hMu 1 F eta (lexx 1)
  (fun k => (hF k).2.1) hMeas (fun k => (hF k).2.2.1) hLimit.
have hEta : is_measure_lp_function mu 1%R eta.
  split; first exact: lexx.
  split; first exact: hMeas.
  split; first exact: hEtaFinite.
  exact: (@finite_lp_norm_countably_measurable R X V N hN mu hMu 1 eta
    (lexx 1) hMeas.1 hEtaFinite).
exists eta; split; first exact: hEta.
split; first exact: hLimit.
exact: (@partial_full_limit_from_subsequence R X (real_norm_metric_space hN) mu hMu
  (fun k x => value (S k) x) eta s hStrict full_summable_field_absolute_series hSub).
Qed.
End FullLoneSeries.
