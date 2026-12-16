(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    The mass of a set of points matched to a configuration entry. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground MetricClosedBalls EuclideanClosedBallCompact
  HausdorffMeasure HausdorffSphericalComparison SphericalMetricDensityTheorems
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostBasic MeasureSupport
  RadonMeasureUP MetricDensities PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalVarifoldOpenRestriction.
From OpenAI2026aer Require Import StationaryDensity RegularityStatement.

From mathcomp Require Import ereal finmap.
From Federer Require Import CompactFiniteCover.
From Federer Require Import Hom InnerNorm InnerClassOneCompactLipschitz
  NormDifferentialUP NormClassOneUP LipschitzUP HausdorffRestrictedLipschitz.
From OpenAI2026aer Require Import ProjectionMass CompactSupportWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MatchedVolume.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set X.
Variable V : set (@metric_subset R G (pi @^-1` U)) -> \bar R.
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation H := (@hausdorff_measure R X m).

Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Variables (p : X -> X) (F : E -> Hom E E) (S K : set X).
Hypotheses (ou : open U) (integral : is_local_integral_varifold V)
  (stationary : variation U = 0%E)
  (dp : is_norm_class_one_field N N U p F)
  (proper : @aer_proper_on_support R n m U V p S)
  (ck : compact K) (ks : K `<=` S).

(** Source for [aer_matched_volume]: blueprint in:finish, paragraph
    preceding eq:in:highermoment. Apply Federer (1969), 2.10.11 and
    2.10.19(3), to the inverse image on the support. No measurable
    choice of one matched point from each fibre is needed. *)
Theorem aer_matched_volume :
  exists C : R, 0 < C /\
    forall A B : set X, A `<=` K ->
      (forall y, A y -> exists x, [ /\ U x, measure_support weight x, B x & p x = y ]) ->
      (H A <= C%:E * weight B)%E.
Proof.
pose D := (U `&` measure_support weight) `&` p @^-1` K.
have cu : D `<=` U by move=> x [[ux _] _].
have cd : compact D := @proper K ck ks.
have [L [lp lip]] := @inner_class_one_compact_lipschitz R E E _ _ hB hB
  U D p (ex_intro _ F dp) cu cd.
have cp : 0 < 2 * L^+m by rewrite mulr_gt0 ?exprn_gt0.
exists (2 * L^+m); split=> // A B ak matches.
pose Y := D `&` B.
have ysub : Y `<=` D := @subIsetl X D B.
have ys : Y `<=` measure_support weight by move=> x [[[_ sx] _] _].
have cover : A `<=` p @` Y.
  move=> y ay; have [x [ux sx bx xy]] := matches y ay.
  exists x=> //; split=> //; split; first by split.
  change (K (p x)); by rewrite xy; exact: ak.
have hm := @hausdorff_measure_is_measure R X m.
have mw := local_varifold_weight_is_measure integral.1.
have small := aer_compact_support_weight ou integral stationary cd cu ysub ys.
have bound := @hausdorff_lipschitz_on_bound R X X D p L m Y lip ysub.
have high := le_trans small (measure_mono mw (@subIsetr X D B)).
have c0 : (0 <= (2 * L^+m)%:E)%E by rewrite lee_fin ltW.
apply: (le_trans (measure_mono hm cover) (le_trans bound _)).
apply: (le_trans _ (lee_wpmul2l c0 high)).
have half : 2 * L^+m*(1/2) = L^+m by rewrite mul1r [2*_]mulrC mulfK ?pnatr_eq0.
by rewrite muleA -EFinM half.
Qed.

End MatchedVolume.
