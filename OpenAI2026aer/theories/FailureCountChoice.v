(** OpenAI (2026), Lemma 7.2. Uniformity in the centre of the subordinate disk. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import CoveringFamilyUP MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  RealMetricBackground MetricClosedBalls HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP BorelRegularMeasureUP TopologicalBorel MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic RealSubsetIntegralGraph RestrictedIntegralIdentity
  ExtendedRealOrderTopology MeasureSubsetIntegral BorelFunctionUP FiniteDominatedNonnegativeIntegral.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities RealNormUP HilbertFormCompactness MetricClosedBalls
  EuclideanHausdorffLebesgue EuclideanClosedBallVolume EuclideanBallVolume.
From OpenAI2026aer Require Import FitPatchData FailureCountBump FailureCountThreshold.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureCountChoice.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation cb := (@metric_closed_ball R X).
Local Notation HT := (@hausdorff_measure R X m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation test := (@aer_fit_test R m 1%N).
Local Notation int u J := (is_measure_integral HT (real_total_integrand u) J%:E).

Variable Q : nat.
Variables (k A B M t L a : R).
Local Notation K := ((2:R)^+m*(1+2^+m* k^+2)).
Local Notation loss := (K+A*(8* B)).
Local Notation box := (cb 0 67).
Local Notation supply c := (forall v : X, N v <= 66 ->
    exists u : X -> R, [ /\ test u, (forall v0, 0 <= u v0),
      (forall v0, a/4 <= N (v0-v) -> u v0 = 0),
      (forall v0, ~ box v0 -> u v0 = 0) &
      forall J0, int u J0 -> c <= J0 ]).

(** Source for [aer_failure_count_choice]: blueprint ce:failed,
    eq:ce:physicalparameters. Normalise the error by the
    volume of the subordinate disk before choosing the
    upper bound for the slope. *)
Definition aer_failure_count_choice (v : R) :=
  exists c e, [ /\ 0 < c, supply c, 0 <= e, 2* e*(1+Q%:R) <= 1/4 &
    forall D, 0 <= D <= v ->
    [ /\ D*(1+M) <= c/4, (1+D)^+m <= 1+e,
      0 <= (L/a^+m)* D^+2 <= t & loss*((L/a^+m)* D^+2) <= e* c ] ].

(** Source for [aer_failure_count_choose]: blueprint ce:failed,
    eq:ce:physicalparameters. The two relative radii can
    be fixed independently of the tolerance of the fit. *)
Theorem aer_failure_count_choose :
    0 <= A -> 0 <= B -> 0 < t -> 0 <= L -> 0 < a <= 1/4 ->
    exists v, 0 < v /\ aer_failure_count_choice v.
Proof.
move=> an bn tp ln aa.
have [c [cp avail]] := @aer_failure_count_bump R m a aa.
have gn : 0 <= L/a^+m := divr_ge0 ln (ltW (exprn_gt0 m (andP aa).1)).
have nn := exprn_ge0 m (ler0n R 2).
have kn := mulr_ge0 nn (addr_ge0 ler01 (mulr_ge0 nn (sqr_ge0 k))).
have paid : 0 <= loss := addr_ge0 kn (mulr_ge0 an (mulr_ge0 (ler0n R 8) bn)).
have [v [e [vp en tiny budget]]] :=
  @aer_failure_count_threshold R m Q M c (L/a^+m) loss t cp gn paid tp.
exists v; split=> //.
by exists c,e.
Qed.
End FailureCountChoice.
