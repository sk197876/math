(** OpenAI (2026), Lemma 7.1. Evaluation of a test in the initial cylinder. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitInitialMassPull.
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
Variable h : X n -> line.
Local Notation phi := (fun (f : X m -> R) (z : GB) => h z.1 * f (p z.1)).
Local Notation pull := (fun (t : R) (f : X m -> R) (z : GB) =>
  phi f (t *: (z.1-a), z.2)).
Local Notation value := (fun (t : R) (f : X m -> R) =>
  radon_value V (pull t f \o inc)).
Local Notation coord := (fun (s : R) (z : X n) => s^-1 *: hor z).
Hypotheses (proj : plane) (var : @allard_local_varifold R n m U V)
  (ch : continuous h) (inner : forall z, N n z <= 150 -> h z = 1)
  (outer : forall z, 150+1 <= N n z -> h z = 0).

(** Source for [aer_fit_initial_pull]: blueprint eq:ce:typical,
    eq:ce:cone. Pull the test back by the dilation. On the
    support in the cylinder the extra cutoff may be removed. *)
Theorem aer_fit_initial_pull s f :
  0 < s -> C s `<=` U -> cone s -> test f ->
  int (measure_restrict mu (C s)) (fun z => f (coord s z)) (value (s^-1) f).
Proof.
move=> sp sub incl ok.
have tp : 0 < s^-1 by rewrite invr_gt0.
have homeo := @allard_bundle_similarity_homeomorphism R n m (s^-1) a tp.
have ct : compact_test GB (pull (s^-1) f).
  exact (@compactly_supported_compose R GB GB _ (homeomorphism_continuous homeo)
    (homeomorphism_with_inverse_proper homeo) (phi f)
    (@aer_fit_initial_bundle_test R m l T p q h f proj ch outer ok)).
have cc := @aer_fit_initial_compact R m l T p q a proj (512*s).
have [mc rc] := allard_local_base_cut_varifold var cc sub.
have hi := radon_value_integral mc rc ct.
have off (z : GB) : ~ C s z.1 -> pull (s^-1) f z = 0.
  move=> out; rewrite /= (@aer_fit_initial_outside R m l T p q a proj h
    s sp outer z.1 out) mul0r //.
rewrite (@allard_local_cut_radon_value R n m U V (C s) (pull (s^-1) f)
  var cc sub ct off) in hi.
pose F (z : X n) := h (s^-1 *: (z-a)) * f (p (s^-1 *: (z-a))).
have vi : int (measure_restrict mu (C s)) F (value (s^-1) f).
  exact (@aer_real_pushforward R GB (cut (C s)) mc (X n) pi F _ hi).
have mm := local_varifold_weight_is_measure var.
apply: (measure_integral_almost_equal (measure_restrict_is_measure mm (C s)) vi).
apply: (measure_null_subset mm _ (allard_support_complement_null mm)).
move=> z [cz bad] sz; apply: bad.
exists (F z)%:E; rewrite !real_total_integrand_graph.
by rewrite /F (@aer_fit_initial_inside R m l T p q a U V proj h f s sp
  inner ok incl z sz cz).
Qed.
End FitInitialMassPull.
