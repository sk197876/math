(** OpenAI (2026), Propositions 7.3 and 8.4.
    The mass above the region of influence has density zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology realfun normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric MetricSubsetBackground MeasureUP MeasureSupport
  Hom NormDifferentialUP NormClassOneUP NormRegularity RealMetricBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalIntegralDensity.
From Federer1959 Require Import NearestPointContinuity.
From Federer Require Import MetricClosedBalls MetricDensities PartialFunctionUP
  InnerNormInequalities EuclideanBallVolume MeasureBasic.
From OpenAI2026aer Require Import StationaryDensity ProjectionMass
  LocalMassControl NearestTube BaseDistance CentreData FailureTent InitialInfluence TentGeometry.
From OpenAI2026aer Require Import CurvaturePower CentreMass.
From Federer Require Import MeasurePushforward.
From Federer Require Import LipschitzUP EuclideanLebesgueDimensions.
From OpenAI2026aer Require Import LiftDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentreDensity.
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
Variable b : X.
Local Notation B := (@metric_closed_ball R X).
Local Notation omega := (euclidean_unit_ball_volume R m).
Hypotheses (ob : U b) (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E).

(** Source for [aer_support_ball_growth]: blueprint lt:monotonicity,
    assertion (1), and ce:new-typical. *)
Lemma aer_support_ball_growth (ou : open U) :
  exists d M, 0 < d /\ 0 < M /\
    forall x s, B b d x -> 0 < s <= d -> (mu (B x s) <= (M*s^+m)%:E)%E.
Proof.
have [e ep near] := (metricType_numDomainType.nbhs_mdistP b U).1
  (open_nbhs_nbhs (conj ou ob)).
have {}ep : (0 : R) < e by [].
have small : B b (e/2) `<=` U.
  by move=> y hy; apply: near; apply: le_lt_trans hy _; lra.
have [v [density _ _]] := aer_2_1_density_closed_balls ou integral stationary
  (divr_gt0 ep (ltr0n R 2)) small.
have [a [ap mass]] := aer_uniform_ball_mass ou integral stationary ob density.
pose M := (v+1)*omega*2^+m.
exists a, (Num.max 1 M); split=> //.
split; first by rewrite lt_max ltr01.
move=> x s nearx ss; apply: (le_trans ((mass a (andb_true_intro (conj ap (lexx _)))).2 x s nearx ss)).
rewrite lee_fin.
by apply: (ler_wpM2r (exprn_ge0 _ (ltW (andP ss).1))); rewrite le_max lexx orbT.
Qed.

Variables (S W : set X) (k : R) (s rho : X -> R) (u : X -> E).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation base := (fun z : L => P (pos z)).
Local Notation len := (fun z : L => N (pos z-P (pos z))).
Hypotheses (tube : @aer_nearest_tube R n m S U k)
  (dist : @aer_base_distance R n U m S W s rho u).
Local Notation t := (fun x : X => s (P x)).
Local Notation R0 := (fun x : X => rho (P x)).
Local Notation z := (fun x : X => N (x-P x)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N0 := (inner_norm (@euclidean_inner_productP R m)).
Variables (horizontal : X -> Y) (failures : set (Y * R)).
Local Notation foot := (fun x : X => horizontal (P x)).
Local Notation T := (fun x : X => aer_tent failures (foot x)).
Local Notation region := (horizontal @^-1` aer_influence failures).
Variables (K A C : R) (j : nat).
Hypotheses (limits : aer_failure_limits failures K)
  (bound : forall x ell, failures (x,ell) -> ell <= 1)
  (ap : 0 < A) (cp : 0 < C)
  (order : (m+4 <= j)%N)
  (compare : forall x, U x -> N0 (foot x) <= A*R0 x)
  (height : forall x, U x -> measure_support mu x -> z x <= C*(T x)^+j)
  (base_bound : forall x, U x -> N (P x-b) <= A*R0 x).
Local Notation disk r := [set y : X | s y < r^+2].
Local Notation ball r := (S `&` (disk r)).
Local Notation proj := (measure_pushforward P mu).
Variables (b1 L0 : R) (G0 : set Y) (graph : Y -> X).
Hypotheses (b1p : 0 < b1) (Lp : 0 < L0)
  (lip : is_metric_lipschitz_bound G0 graph L0)
  (inverse : forall r0, 0 < r0 <= b1 -> forall y, ball r0 y ->
    [ /\ G0 (horizontal y), graph (horizontal y) = y & N0 (horizontal y) <= A*r0 ]).

(** Source for [aer_centre_density]: blueprint ce:center,
    eq:ce:geometry and eq:ce:influence, and in:finish,
    eq:in:influencemass. Cover the projection of the support by
    balls of radius half the value of the tent function. This
    gives the density estimate directly for the projected mass. *)
Theorem aer_centre_density (e : R) :
  0 < e -> exists delta, 0 < delta /\ forall r, 0 < r <= delta ->
    (proj (ball r `&` region) <= (e*r^+m)%:E)%E.
Proof.
move=> ep.
have [d [M [dp [mp mass]]]] := aer_support_ball_growth (aer_tube_open tube).
pose a := Num.min d b1.
have pa : 0 < a by rewrite /a lt_min dp b1p.
have ad : a <= d by rewrite /a ge_min lexx.
have ab : a <= b1 by rewrite /a ge_min lexx orbT.
have growth : forall x h, B b a x -> 0 < h <= a ->
    (mu (B x h) <= (M*h^+m)%:E)%E.
  move=> x h bx /andP[hp ha].
  exact: mass _ _ (le_trans bx ad) (andb_true_intro (conj hp (le_trans ha ad))).
pose Dom := fun r => (U `&` measure_support mu) `&` (P @^-1` (ball r `&` region)).
have data : forall r, 0 < r <= a -> forall x, Dom r x ->
    [ /\ G0 (foot x), N (x-graph (foot x)) <= C*T x, 0 < T x,
      N0 (foot x) <= A*r & N (x-b) <= (C*A+A)*r ].
  move=> r /andP[rp ra] x [[ux sx] [by0 hit]].
  have [gx same near] := inverse (andb_true_intro (conj rp (le_trans ra ab))) by0.
  have [es ny] := aer_tent_size limits bound (foot x).
  have jp : (1 <= j)%N := leq_trans (erefl true : (1 <= 4)%N)
    (leq_trans (leq_addl m 4) order).
  have u1 := aer_witness_power es jp; rewrite expr1 in u1.
  have high := le_trans (height ux sx) (ler_wpM2l (ltW cp) u1).
  split=> //; first by rewrite same.
  have [/andP[_ lt] _ _] := aer_centre_distance tube dist ap compare rp ux by0.2.
  apply: (le_trans (metric_triangle x (P x) b)).
  rewrite !inner_metric_distanceE mulrDl -mulrA.
  exact (lerD (le_trans high (ler_wpM2l (ltW cp) (le_trans ny near)))
    (le_trans (base_bound ux) (ler_wpM2l (ltW ap) (ltW lt)))).
have [_ _ _ density] := limits.
have orig := fun y => (aer_tent_size limits bound y).2.
have tent := aer_tent_lipschitz ler01 bound.
have [delta [pdel small]] := aer_lift_density (local_varifold_weight_is_measure integral.1)
  mp pa cp Lp ap (addr_gt0 (mulr_gt0 cp ap) ap) tent orig lip growth density data ep.
exists delta; split=> // r hr.
by rewrite /measure_pushforward (aer_weight_on_support integral.1); apply: small.
Qed.
End CentreDensity.
