(** OpenAI (2026), Lemma 2.1(4) and Proposition 8.4.
    A mean value inequality for the displacement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology realfun normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MetricSubsetBackground MeasureUP MeasureSupport
  Hom NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation.
From Federer1959 Require Import NearestPointContinuity.
From Federer Require Import MetricClosedBalls MetricDensities PartialFunctionUP
  InnerNormInequalities EuclideanBallVolume MeasureBasic.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic
  MeasureSubsetIntegral MeasureRestriction MeasureIntegralUP SummableRealFunctionUP
  CoveringFamilyUP RadonSupport NormClassOneRestriction.
From Allard Require Import AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import ProjectionMass MeanHeightTest MeanHeightPlane
  MeanHeightBound NearestTube RadialMeanTest WeakSubharmonic MeanValue.
From OpenAI2026aer Require Import MeanUpper WeightedStationarity.
From Federer Require Import MeasureIntegralUniqueness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanHeightBall.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation G := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R G (pt @^-1` U)).
Local Notation pos := (fun z : L => pt (set_val z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Variables (S : set X) (k : R).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation z := (fun x : X => N (x-P x)).
Local Notation omega := (euclidean_unit_ball_volume R m).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E)
  (mp : (0 < m)%N).
Variable a : X.
Variables (H M r : R) (h : X -> E).
Local Notation L0 := (aer_mean_height_coefficient m%:R k M).
Local Notation W := (@metric_open_ball R X a r).
Local Notation closed := (@metric_closed_ball R X a r).
Local Notation test := (aer_mean_height_test S a H L0).
Hypotheses (rp : 0 < r) (hp : 0 <= H) (M0 : 0 <= M)
  (support : measure_support mu a) (inside : closed `<=` U)
  (mean : forall y, S y -> @allard_is_finite_mean_curvature R n m S y (h y))
  (scale : 32*L0*r^+2 <= 1)
  (small : forall x, W x -> measure_support mu x -> 4*k*z x <= 1)
  (bend : forall x, W x -> measure_support mu x -> (N (h (P x)))^+2 <= M*H).

(** Source for [aer_mean_height_factor]: blueprint in:finish,
    eq:in:highermoment. The coefficient is fixed independently
    of the point and the radius. *)
Lemma aer_mean_height_factor : 0 < L0.
Proof.
have pos := mulr_ge0 (mulr_ge0 (ler0n R 2) (ler0n R m)) (sqr_ge0 k).
by rewrite /aer_mean_height_coefficient mulr_gt0 ?ltr0n // ltr_wpDr // ltr_wpDr.
Qed.

Local Notation cut := (@aer_bundle_cut R n m U W).

(** Source for [aer_mean_height_ball]: blueprint lt:monotonicity,
    item:lt:mon:mean, and in:finish, eq:in:highermoment.
    The two bounds on the displacement and mean curvature are
    required only on the support. *)
Theorem aer_mean_height_ball :
  exists b, is_measure_integral V
    (real_total_integrand (cut (fun l => test (pos l)))) b /\
    ((omega*r^+m*(z a)^+2)%:E <= b)%E.
Proof.
destruct (aer_mean_height_fields tube a H L0) as [F [D [w [Y [dp du grad dy tr]]]]].
have wu : W `<=` U by move=> x wx; apply: inside; exact (ltW wx).
have op := @aer_ball_interior R n a r.
have duw := norm_class_one_field_open_restriction wu op du.
have dyw := norm_class_one_field_open_restriction wu op dy.
have lp := ltW aer_mean_height_factor.
have testp x (_ : W x) : 0 <= test x.
  exact (mulr_ge0 (addr_ge0 (mulr_ge0 lp (sqr_ge0 _)) ler01) (addr_ge0 (sqr_ge0 _) hp)).
have trace : @aer_trace_subharmonic R n m U V W Y.
  apply: (measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono integral.1.1 _
    (radon_support_complement_null integral.1.1 integral.1.2))=> l sl wl.
  have [ux sx] := aer_bundle_support integral.1 sl.
  have near : N (pos l-a) <= r.
    have ha : mdist a (pos l) < r := wl.
    by move: (ltW ha); rewrite inner_metric_distanceE -opprB inner_normN.
  have bd := le_trans (ler_wpM2l (mulr_ge0 (ler0n R 32) lp)
    (lerXn2r 2 (inner_norm_nonnegative hB _) (ltW rp) near)) scale.
  have pos0 := aer_mean_height_plane tube (set_val l).2 mp M0 hp ux
    (norm_class_one_differential dp ux) (mean (aer_tube_range tube ux))
    (small wl sx) (bend wl sx) bd.
  by rewrite /= (tr _ _ ux) mulr_ge0 ?ler0n.
have [b [ib low]] := aer_2_1_trace_mean (aer_tube_open tube) integral stationary
  support rp inside duw testp mp (fun x wx => grad x (wu x wx)) dyw trace.
have [c [iv ic]] := aer_bundle_ball_integral integral duw testp.
have bc := measure_integral_unique ib ic.
exists b; split; first by rewrite bc.
apply: (le_trans _ low); rewrite lee_fin /aer_mean_height_test subrr inner_norm0
  expr0n /= mulr0 add0r mul1r.
apply: (ler_wpM2l (mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2)
  (ltW (exprn_gt0 m rp)))).
by rewrite lerDl.
Qed.

End MeanHeightBall.
