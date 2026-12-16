(** OpenAI (2026), Lemma 7.1. The mass estimate at the first fitting scale. *)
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
From OpenAI2026aer Require Import FitInitialMassLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitInitialMass.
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

(** Source for [aer_fit_initial_shift]: blueprint ce:fit.
    Translation preserves Hausdorff measure on the base. *)
Lemma aer_fit_initial_shift (Y : E m) (u : E m -> R) :
  test (fun x => u (x-Y)) -> int HT u (radon_value HT (fun x => u (x-Y))).
Proof.
move=> ok.
pose F := fun x : X m => (x-Y : X m).
pose G0 := fun x : X m => (x+Y : X m).
have left : cancel F G0 by move=> x; rewrite /F /G0 subrK.
have iso (x z : X m) : mdist (F x) (F z) = mdist x z.
  by rewrite !inner_metric_distanceE /F opprB addrA subrK.
have image : measure_pushforward F HT = HT.
  apply: funext=> A; rewrite /measure_pushforward.
  rewrite -(@hausdorff_isometric_embedding_invariance R [the metricType R of X m]
    [the metricType R of X m] F G0 left iso m (F @^-1` A)).
  congr (HT _); apply/seteqP; split.
  - by move=> z [x ax <-].
  move=> z az; exists (G0 z); rewrite ?/preimage /= /F /G0 /= addrK //.
have mm := @hausdorff_measure_is_measure R [the metricType R of X m] m.
have iv := @aer_real_pushforward R (X m) HT mm (X m) F u _
  (@aer_fit_initial_lebesgue R m _ ok).
by rewrite image in iv.
Qed.

(** Source for [aer_fit_initial_mass]: blueprint ce:fit.
    Translate all tests on the base by the rescaled centre
    and restore the factor of volume after the comparison. *)
Theorem aer_fit_initial_mass (M : R) :
  0 < M -> exists s0, 0 < s0 /\ forall s, 0 < s <= s0 ->
  forall y, N m y <= s -> @aer_fit_patch_mass R m l p q a U V Q (512*s) s y M.
Proof.
move=> positive.
have [r [rp all]] := @aer_fit_initial_limit R m l T p q a U V Q mp var chart M positive.
exists r; split=> // s ss y small u ok.
have sp := (andP ss).1.
pose Y := s^-1 *: y.
have yn : N m Y <= 1.
  by rewrite /Y inner_normZ normfV (gtr0_norm sp) mulrC ler_pdivrMr // mul1r.
pose f := fun z : X m => u (z-Y).
have testf : test f := @aer_fit_initial_translate R m u Y ok yn.
have [I [iv bound]] := all _ ss _ testf.
exists I, (radon_value HT f); split.
- have same : (fun z : X n => u (s^-1 *: (hor z-y))) =
      (fun z : X n => f (s^-1 *: hor z)).
    by apply: funext=> z; rewrite scalerBr.
  by rewrite same.
- exact (@aer_fit_initial_shift Y u testf).
have pp := exprn_gt0 m sp.
have eqn (J : R) : I-s^+m*J = ((s^-1)^+m * I - J)*s^+m.
  by rewrite mulrBl exprVn [(_^-1*I)*_]mulrAC mulVf ?gt_eqF // mul1r [J*_]mulrC.
rewrite eqn normrM (gtr0_norm pp).
exact (ler_wpM2r (ltW pp) bound).
Qed.
End FitInitialMass.
