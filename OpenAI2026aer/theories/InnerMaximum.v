(** OpenAI (2026), Lemma 2.1(4) and Proposition 8.4.
    A uniform pointwise estimate on the inner ball. *)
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
From OpenAI2026aer Require Import MeanHeightBall MeanHeightAverage.
From mathcomp Require Import ring lra.
From Federer Require Import MeasureRestriction BorelRegularMeasureUP
  RadonBorelRegularity RadonMeasureUP TopologicalBorel.
From OpenAI2026aer Require Import TubeSelectedEnergy InnerConfiguration InnerTube
  HeightSize BaseDistance InnerAmbientBall.

From OpenAI2026aer Require Import MeanHeightSup.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InnerMaximum.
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
Variables (W : set X) (s rho : X -> R) (u : X -> E) (F : E -> Hom E E).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (dp : is_norm_class_one_field N N U P F).
Local Notation t := (fun x : X => s (P x)).
Local Notation R0 := (fun x : X => rho (P x)).
Local Notation disk r := [set x : X | t x < r^+2].
Local Notation big r := (pos @^-1` (disk (3*r/4))).
Local Notation frac := (1/16:R).
Local Notation len := (fun l : L => z (pos l)).
Local Notation second r B := (is_measure_integral (measure_restrict V (big r))
  (real_total_integrand (fun l => (len l)^+2)) B%:E).
Variables (b : X) (h : X -> E) (A D M N0 d1 : R).
Local Notation L0 := (aer_mean_height_coefficient m%:R k M).
Hypotheses (ub : U b) (ap : 0 <= A) (dp0 : 0 <= D)
  (mp0 : 0 <= M) (np0 : 0 <= N0) (d1p : 0 < d1)
  (base_bound : forall x, U x -> N (P x-b) <= A*R0 x)
  (height : forall x, U x -> measure_support mu x -> t x < 1 -> z x <= D*R0 x)
  (mean : forall y, S y -> @allard_is_finite_mean_curvature R n m S y (h y))
  (mass : forall r, 0 < r <= d1 -> (V (big r) <= (N0*r^+m)%:E)%E).

(** Source for [aer_mean_height_scales]: blueprint lt:monotonicity,
    item:lt:mon:mean, and in:finish, eq:in:highermoment.
    Fix the coefficient of the curvature estimate before choosing
    the radius of the ambient test. *)
Lemma aer_mean_height_scales :
  exists d, 0 < d /\ forall r, 0 < r <= d ->
    [ /\ 32*L0*(frac*r)^+2 <= 1, 3*r/4 <= 1 &
      forall x, U x -> measure_support mu x -> disk (3*r/4) x -> 4*k*z x <= 1 ].
Proof.
have lp := aer_mean_height_factor m k mp0.
have k0 := aer_tube_curvature tube.
have g0 := mulr_ge0 (ler0n R 4) k0.
have c0 := mulr_ge0 g0 dp0.
have f0 := mulr_ge0 (ler0n R 32) (ltW lp).
pose C := 1+32*L0+4*k*D.
have cp : 0 < C by rewrite /C ltr_wpDr // ltr_wpDr.
exists (Num.min 1 (1/C)); split; first by rewrite lt_min ltr01 divr_gt0.
move=> r; rewrite le_min=> /andP[rp /andP[r1 rc]].
have bound : C*r <= 1 by rewrite mulrC -ler_pdivlMr.
have le : 3*r/4 <= r by lra.
split; [|exact (le_trans le r1)|].
- have fr : 0 < frac*r <= r.
    have hi : frac <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
    by rewrite (ler_piMl (ltW rp) hi) mulr_gt0 ?divr_gt0.
  have hi := ler_piMr (ltW (andP fr).1) (le_trans (andP fr).2 r1).
  have small : (frac*r)^+2 <= r by rewrite expr2; exact (le_trans hi (andP fr).2).
  apply: (le_trans _ bound); apply: ler_pM=> //; first exact (sqr_ge0 _).
  exact (le_trans (ler_wpDl ler01 (lexx _)) (ler_wpDr c0 (lexx _))).
move=> x ux sx tx.
have [nr _ _ _ _] := aer_height_size tube dist dp ux.
have tr : t x < (3*r/4)^+2 := tx.
have p : 0 < 3*r/4 by rewrite divr_gt0 ?mulr_gt0.
have lt : R0 x <= r.
  rewrite leNgt; apply/negP=> rev.
  by move: tr; rewrite ((aer_base_radius tube dist dp).1 x ux) ltNge
    (lerXn2r 2 (ltW p) nr (le_trans le (ltW rev))).
have one := lt_le_trans tr (exprn_ile1 2 (ltW p) (le_trans le r1)).
have dz := le_trans (height ux sx one) (ler_wpM2l dp0 lt).
apply: (le_trans (ler_wpM2l g0 dz) (le_trans _ bound)).
rewrite mulrA; apply: (ler_wpM2r (ltW rp)).
exact (ler_wpDl (addr_ge0 ler01 f0) (lexx _)).
Qed.

Variable C : R.

(** Source for [aer_inner_maximum]: blueprint in:finish,
    eq:in:selectedenergy and eq:in:highermoment. The estimate
    is uniform in the point, radius and value of H once the
    two coefficients C and M are fixed. *)
Theorem aer_inner_maximum :
  exists d, 0 < d /\ forall r H B, 0 < r <= d -> 0 <= H ->
    second r B -> B <= C*H*r^+m ->
    (forall x, U x -> measure_support mu x -> disk (3*r/4) x ->
      (N (h (P x)))^+2 <= M*H) ->
    forall a, U a -> measure_support mu a -> disk (1/4*r) a ->
      (z a)^+2 <= 2*(C+N0)/(omega*frac^+m)*H.
Proof.
have [d2 [d2p room]] := aer_inner_ambient_ball tube dist dp ub ap dp0 base_bound height.
have [d3 [d3p test]] := aer_mean_height_scales.
exists (Num.min d1 (Num.min d2 d3)); split; first by rewrite !lt_min d1p d2p d3p.
move=> r H B; rewrite !le_min=> /andP[rp /andP[rd1 /andP[rd2 rd3]]] hp bi high bend.
move=> a ua sa ha.
have [inside sub] := room r (andb_true_intro (conj rp rd2)) a ua sa ha.
have [scale _ small] := test r (andb_true_intro (conj rp rd3)).
have tp : 0 < frac by rewrite divr_gt0.
have md : measure_measurable V (big r).
  exact (borel_regular_borel_measurable integral.1.1
    (radon_borel_regular integral.1.1 integral.1.2)
    (open_borel_set (aer_inner_tube_open tube dist dp (3*r/4)))).
apply: (aer_mean_height_sup tube integral stationary mp rp tp hp mp0 sa inside
  mean scale _ _ md _ (mass (andb_true_intro (conj rp rd1))) bi high).
- move=> x wx sx; exact (small x (inside x (ltW wx)) sx (sub x (ltW wx))).
- move=> x wx sx; exact (bend x (inside x (ltW wx)) sx (sub x (ltW wx))).
move=> l wl; exact (sub _ (ltW wl)).
Qed.
End InnerMaximum.
