(** OpenAI (2026), Lemma 7.2. A horizontal test of fixed positive integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  RealMetricBackground MetricClosedBalls HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP BorelRegularMeasureUP TopologicalBorel MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic RealSubsetIntegralGraph RestrictedIntegralIdentity
  ExtendedRealOrderTopology MeasureSubsetIntegral BorelFunctionUP FiniteDominatedNonnegativeIntegral.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities RealNormUP HilbertFormCompactness MetricClosedBalls
  EuclideanHausdorffLebesgue EuclideanClosedBallVolume EuclideanBallVolume.
From OpenAI2026aer Require Import GluedJet FitPatchData FitTestLayers MassLevels FailureSplitBump.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureCountBump.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation cb := (@metric_closed_ball R X).
Local Notation HT := (@hausdorff_measure R X m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation test := (@aer_fit_test R m 1%N).
Local Notation int u J := (is_measure_integral HT (real_total_integrand u) J%:E).

(** Source for [aer_failure_count_bump]: blueprint ce:failed,
    eq:ce:physicalparameters. Use a scalar test equal to a
    fixed positive constant on a disk of radius a/8. *)
Theorem aer_failure_count_bump (a : R) :
    0 < a <= 1/4 -> exists c, 0 < c /\
    forall z : X, N z <= 66 ->
    exists u : X -> R, [ /\ test u, (forall v, 0 <= u v),
      (forall v, a/4 <= N (v-z) -> u v = 0),
      (forall v, ~ cb 0 67 v -> u v = 0) &
      forall J, int u J -> c <= J ].
Proof.
move=> /andP[ap small].
have rr : 0 < a/8 <= 1 by apply/andP; split; lra.
have [B [bp supply]] := @aer_failure_split_test R m 1%N (a/8) rr.
have ip : 0 < B^-1 by rewrite invr_gt0.
have cp : 0 < B^-1/2 by lra.
have op := (euclidean_unit_ball_volumeE R m).2.
exists (B^-1/2*(omega*(a/8)^+m)); split.
- exact (mulr_gt0 cp (mulr_gt0 op (exprn_gt0 m (andP rr).1))).
move=> z nz.
have wide : N z <= 68 by lra.
have [u [tu high flat out]] := supply z wide.
pose v x := B^-1* u x.
have pos x : 0 <= v x := mulr_ge0 (ltW ip) (andP (high x)).1.
have off x (far : a/4 <= N (x-z)) : v x = 0.
  by rewrite /v out ?mulr0 //; lra.
exists v; split; [exact tu|exact pos|exact off| |].
- move=> x far; apply: off; have hi : 67 < N x.
    rewrite ltNge; apply/negP=> near; apply: far.
    by rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
  have tri := inner_norm_triangle IP (x-z) z.
  by rewrite subrK in tri; lra.
move=> J ji.
apply: (@aer_mass_lower_level R X HT (@hausdorff_measure_is_measure R X m)
  v J (B^-1/2) (omega*(a/8)^+m) (cb z (a/8)) cp ji pos).
- move=> x; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE=> hx.
  by rewrite /v (flat x hx) mulr1; lra.
by rewrite (@euclidean_hausdorff_spherical_lebesgue R m _).1
  (euclidean_closed_ball_normalized_volume z (ltW (andP rr).1)).
Qed.
End FailureCountBump.
