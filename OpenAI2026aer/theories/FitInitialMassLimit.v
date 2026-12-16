(** OpenAI (2026), Lemma 7.1. Uniform convergence on the initial cylinders. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP HilbertFormCompactness.
From OpenAI2026aer Require Import DescentScale FailureTent.
From Federer Require Import TensorUP Hom Bilinear CoveringFamilyUP
  MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting ComparisonAdaptedProjections.
From OpenAI2026aer Require Import InitialCylinder.
From OpenAI2026aer Require Import FitFamily FitAcceptance InwardFailedEntries
  TypicalPoints.
From OpenAI2026aer Require Import GluedMinimal GluedJet GluedInitial.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact
  InnerNormInequalities RealMetricBackground CompactSupportFunctionUP
  NormRegularity.
From Menne2010 Require Import ApproximationStatement.
From OpenAI2026aer Require Import TypicalCylinder FitPatchData FitTestLayers
  BundleCut ChartCutoff InwardSignedWeight CompactPatchTest FitInitialMassNet.
From Federer Require Import EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  EuclideanHausdorffLebesgue HausdorffIsometricEmbedding OrthogonalMaps
  AdjointCriteria MeasurePushforward MeasureScaleIntegral.
From Allard Require Import AllardWeakTopology AllardPlaneCarrier AllardSetVarifold.
From OpenAI2026aer Require Import PlaneTangent RealIntegrals FitInitialMassTests.

From Federer Require Import HomeomorphismUP EquivariantPushforward
  DaniellSpacePushforward MeasureIntegralAlmostEquality MeasureAlmostBasic.
From Allard Require Import AllardLocalIntegralDensity AllardLocalLimitStationary
  AllardLocalVarifoldSimilarity AllardBesicovitchMeasures.
From OpenAI2026aer Require Import FitInitialMassCylinder.
From Federer Require Import EuclideanBallVolume TopologicalBorel
  SummableRealArithmetic MeasureAlmostUP.
From Allard Require Import AllardLocalWeightRegularity.
From OpenAI2026aer Require Import WeightComparison MeanHeightAverage.
From OpenAI2026aer Require Import FitInitialMassPull FitInitialMassUniform
  FitInitialMassPlane FitInitialMassComparison FitInitialMassBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitInitialMassLimit.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation K := (cb m 0 75).
Local Notation test := (@aer_fit_initial_test R [the metricType R of X m] K).
Local Notation compact_test Z := (@compactly_supported_continuous_functions R Z).
Local Notation plane := (@menne_3_14_projections R m l T p q).
Local Notation HT := (@hausdorff_measure R (X m) m).
Local Notation int mu0 f I := (is_measure_integral mu0 (real_total_integrand f) I%:E).

Variables (a : X n) (U : set (X n)).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cylinder := (@aer_cylinder R m l a p q).
Local Notation cut C := (@allard_local_base_cut R n m U V C).
Local Notation C s := (cylinder (512*s)).
Local Notation hor := (fun z : X n => p (z-a)).
Local Notation ver := (fun z : X n => q (z-a)).
Local Notation cone s := (forall z, measure_support mu z -> C s z ->
  N l (ver z) <= N m (hor z)).
Variable Q : nat.
Hypotheses (mp : (0 < m)%N) (var : @allard_local_varifold R n m U V)
  (chart : @aer_initial_chart R m l U V a Q T p q).

(** Source for [aer_fit_initial_limit]: blueprint eq:ce:typical,
    ce:fit. The family of tests is uniformly bounded and
    equicontinuous. A common ambient cutoff suffices before
    passing to the plane. *)
Theorem aer_fit_initial_limit M :
  0 < M -> exists s0, 0 < s0 /\ forall s, 0 < s <= s0 ->
  forall f, test f -> exists I,
    int (measure_restrict mu (C s)) (fun z => f (s^-1 *: hor z)) I /\
    `|(s^-1)^+m * I - Q%:R * radon_value HT f| <= M.
Proof.
move=> positive.
have [h [ch inside outer]] := @aer_fit_initial_cutoff R m l.
have [B [t [bp [tp small]]]] := @aer_fit_initial_bound R m l T p q a U V Q var chart.
have [qp [proj [limit _]]] := chart.
pose phi (f : X m -> R) (z : GB) := h z.1 * f (p z.1).
pose J (f : X m -> R) := Q%:R * radon_value HT f.
pose W (f : X m -> R) (u : R) :=
  radon_value V (fun z : L => phi f (u *: ((inc z).1-a), (inc z).2)).
pose F (s : R) (f : X m -> R) := (s^-1)^+m * W f (s^-1).
have pointwise f (ok : test f) e (ep : 0 < e) :
    exists r, 0 < r /\ forall s, 0 < s <= r -> `|F s f-J f| <= e.
  have ct := @aer_fit_initial_bundle_test R m l T p q h f proj ch outer ok.
  have cv := limit (phi f) ct.
  rewrite (@aer_fit_initial_plane R m l T p q Q h f mp qp proj inside ok) in cv.
  exact (@aer_fit_initial_tail R (fun u => u^+m * W f u) (J f) e cv ep).
have iv s (ss : 0 < s <= t) f (ok : test f) :
    int (measure_restrict mu (C s)) (fun z => f (s^-1 *: hor z)) (W f (s^-1)).
  have [sub incl _] := small s ss.
  exact (@aer_fit_initial_pull R m l T p q a U V h proj var ch inside outer
    s f (andP ss).1 sub incl ok).
have bound s (ss : 0 < s <= t) f g (ok : test f) (good : test g)
    e (ep : 0 < e) (dist : forall x, `|f x-g x| <= e) : `|F s f-F s g| <= e*B.
  have [_ _ mass] := small s ss.
  exact (@aer_fit_initial_difference R m l T p q a U V s B e f g _ _ var proj
    (andP ss).1 ep mass (iv _ ss _ ok) (iv _ ss _ good) dist).
have [r [/andP [rp rt] all]] := @aer_fit_initial_uniform R
  [the metricType R of X m] K 0 F J B t M
  (@euclidean_closed_metric_ball_compact R m 0 75) bp tp positive pointwise bound.
exists r; split=> // s ss f ok.
exists (W f (s^-1)); split; last exact (all _ ss _ ok).
exact (iv _ (introT andP (conj (andP ss).1 (le_trans (andP ss).2 rt))) f ok).
Qed.
End FitInitialMassLimit.
