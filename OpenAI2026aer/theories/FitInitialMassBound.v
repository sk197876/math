(** OpenAI (2026), Lemma 7.1. Scale and volume of the cylinders. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitInitialMassBound.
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
Local Notation omega := (euclidean_unit_ball_volume R m).

(** Source for [aer_fit_initial_bound]: blueprint eq:ce:cone.
    A single cone and a single mass bound serve for all
    tests and all sufficiently small scales. *)
Theorem aer_fit_initial_bound :
  @allard_local_varifold R n m U V -> @aer_initial_chart R m l U V a Q T p q ->
  exists B t : R, 0 < B /\ 0 < t /\ forall s, 0 < s <= t ->
    [ /\ C s `<=` U, cone s & (mu (C s) <= (B*s^+m)%:E)%E ].
Proof.
move=> var [_ [proj [_ start]]].
have [d [dp all]] := start 1 ltr01.
pose B := (Q%:R+1)*omega*2^+m*1024^+m.
have op := (@euclidean_unit_ball_volumeE R m).2.
have qp : 0 < (Q%:R:R)+1 by apply: lt_le_trans ltr01 _; rewrite lerDr ler0n.
have bp : 0 < B by rewrite /B !mulr_gt0 ?exprn_gt0 ?ltr0n.
exists B, (d/1024); split; first exact bp.
split; first exact (divr_gt0 dp (ltr0n R 1024)).
move=> s /andP [sp st].
have big : 0 < 1024*s <= d.
  apply/andP; split; first exact (mulr_gt0 (ltr0n R 1024) sp).
  rewrite mulrC -ler_pdivlMr; [exact st | exact (ltr0n R 1024)].
have small : 0 < 512*s <= d.
  apply/andP; split; first exact (mulr_gt0 (ltr0n R 512) sp).
  apply: le_trans _ (andP big).2; by rewrite (ler_pM2r sp) ler_nat.
have [sub [incl _]] := all _ small.
split; first exact sub.
- move=> z sz cz; by have [_ le] := incl z sz cz; rewrite mul1r in le.
have [_ [_ [ball _]]] := all _ big.
have ab : cb n a (1024*s) a by rewrite /metric_closed_ball /= mdistxx
  (ltW (andP big).1).
have whole : 0 < 1024*s <= 1024*s by rewrite (andP big).1 lexx.
have bound := ball _ _ ab whole.
rewrite exprMn mulrA in bound.
apply: le_trans _ bound.
apply: (measure_mono (local_varifold_weight_is_measure var)).
have eqn : 1024*s = 512*s+512*s by rewrite -mulrDl -natrD.
by rewrite eqn; exact (@aer_fit_initial_cylinder R m l T p q a proj _).
Qed.

(** Source for [aer_fit_initial_difference]: blueprint ce:fit.
    A uniform error on a test costs at most that error
    times the volume bound after normalisation. *)
Lemma aer_fit_initial_difference (s B e : R) (f g : X m -> R) I J :
  @allard_local_varifold R n m U V -> plane ->
  0 < s -> 0 < e -> (mu (C s) <= (B*s^+m)%:E)%E ->
  int (measure_restrict mu (C s)) (fun z => f (s^-1 *: hor z)) I ->
  int (measure_restrict mu (C s)) (fun z => g (s^-1 *: hor z)) J ->
  (forall z, `|f z-g z| <= e) ->
  `|(s^-1)^+m * I - (s^-1)^+m * J| <= e*B.
Proof.
move=> var proj sp ep mass fi gi dist.
have mm := local_varifold_weight_is_measure var.
have mc := measure_restrict_is_measure mm (C s).
have ck := @aer_fit_initial_compact R m l T p q a proj (512*s).
have md := allard_local_weight_borel_measurable var
  (closed_borel_set (compact_closed (@metric_hausdorff R (X n)) ck)).
have fin : mu (C s) \is a fin_num.
  rewrite ge0_fin_numE; last exact (measure_nonnegative mm _).
  exact (le_lt_trans mass (ltry _)).
have le : fine (mu (C s)) <= B*s^+m by rewrite -lee_fin (fineK fin).
have ci := aer_restricted_constant mm md (ltW ep) fin.
have bound : `|I-J| <= e*(B*s^+m).
  apply: le_trans _ (ler_wpM2l (ltW ep) le).
  apply: (aer_real_integral_bound_ae mc (real_total_integral_subtract mc fi gi) ci).
  apply: (measure_almost_everywhere_mono mc _ (measure_almost_everywhere_true mc))
    => x _; exact (dist _).
rewrite -mulrBr exprVn normrM (gtr0_norm (ltac:(by rewrite invr_gt0
  exprn_gt0) : 0 < (s^+m)^-1)) mulrC.
by rewrite ler_pdivrMr ?exprn_gt0 // -[e*B*_]mulrA.
Qed.
End FitInitialMassBound.
