(** OpenAI (2026), Lemma 2.1(4) and Proposition 8.4.
    A pointwise bound on a smaller ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology realfun normedtype ring.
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
From OpenAI2026aer Require Import MeanHeightBall MeanHeightAverage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanHeightSup.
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
Variables (a : X) (H M r t : R) (h : X -> E).
Local Notation L0 := (aer_mean_height_coefficient m%:R k M).
Local Notation W := (@metric_open_ball R X a (t*r)).
Local Notation closed := (@metric_closed_ball R X a (t*r)).
Local Notation test := (aer_mean_height_test S a H L0).
Local Notation len := (fun l : L => z (pos l)).
Hypotheses (rp : 0 < r) (tp : 0 < t) (hp : 0 <= H) (M0 : 0 <= M)
  (support : measure_support mu a) (inside : closed `<=` U)
  (mean : forall y, S y -> @allard_is_finite_mean_curvature R n m S y (h y))
  (scale : 32*L0*(t*r)^+2 <= 1)
  (small : forall x, W x -> measure_support mu x -> 4*k*z x <= 1)
  (bend : forall x, W x -> measure_support mu x -> (N (h (P x)))^+2 <= M*H).

(** Source for [aer_mean_height_sup]: blueprint in:finish,
    eq:in:selectedenergy and eq:in:highermoment. Apply the mean
    value inequality on an ambient ball of radius t r contained
    in the part of the tube on which the second moment is known. *)
Theorem aer_mean_height_sup (D : set L) (B C A : R) :
  measure_measurable V D -> (pos @^-1` W) `<=` D ->
  (V D <= (C*r^+m)%:E)%E ->
  is_measure_integral (measure_restrict V D)
    (real_total_integrand (fun l => (len l)^+2)) B%:E ->
  B <= A*H*r^+m ->
  (z a)^+2 <= 2*(A+C)/(omega*t^+m)*H.
Proof.
move=> md sub mass second upper.
have tr := mulr_gt0 tp rp.
have [b [ib low]] := aer_mean_height_ball tube integral stationary mp tr hp M0
  support inside mean scale small bend.
have lp := aer_mean_height_factor m k M0.
have r1 : L0*(t*r)^+2 <= 1.
  have bd := scale; rewrite -mulrA in bd.
  by apply: (le_trans _ bd); rewrite (ler_pMl _ (mulr_gt0 lp (exprn_gt0 2 tr))) ler1n.
have avg : (b <= (2*(B+H*(C*r^+m)))%:E)%E.
  apply: (aer_mean_height_average integral.1.1 md hp mass second ib).
  - move=> l dl; rewrite /aer_bundle_cut; case: asboolP=> wl; last first.
      exact (mulr_ge0 (ler0n R 2) (addr_ge0 (sqr_ge0 _) hp)).
    have near : N (pos l-a) <= t*r.
      have ha : mdist a (pos l) < t*r := wl.
      by move: (ltW ha); rewrite inner_metric_distanceE -opprB inner_normN.
    have hi := le_trans (ler_wpM2l (ltW lp)
      (lerXn2r 2 (inner_norm_nonnegative hB _) (ltW tr) near)) r1.
    apply: (ler_wpM2r (addr_ge0 (sqr_ge0 (len l)) hp)).
    by rewrite -[leRHS]mulr1 mulr_natl mulr2n lerD2r.
  move=> l outside; rewrite /aer_bundle_cut; case: asboolP=> // wl.
  by case: (outside (sub l wl)).
have pos0 := mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m tp).
have high : omega*(t*r)^+m*(z a)^+2 <= 2*(A*H*r^+m+H*(C*r^+m)).
  have raw := le_trans low avg; rewrite lee_fin in raw.
  exact (le_trans raw (ler_wpM2l (ler0n R 2) (lerD upper (lexx _)))).
rewrite mulrAC ler_pdivlMr // -(ler_pM2r (exprn_gt0 m rp)).
rewrite exprMn in high.
apply: (le_trans _ (le_trans high _)); rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

End MeanHeightSup.
