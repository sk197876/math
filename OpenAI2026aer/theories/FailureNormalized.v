(** OpenAI (2026), Lemma 7.2. The choice of units in the separation assertion. *)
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
From Federer Require Import MetricDensities MeasureApproximateTangentUP PartialFunctionUP
  LipschitzUP TangentConeUP EuclideanBallVolume MetricClosedBalls.
From Allard Require Import AllardLocalFirstVariation.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TiltBlock NearestTube ShapeTrace InwardFailedEntries
  FailureSimilarity FailurePlane FailureDensity FailureCylinder.
From OpenAI2026aer Require Import TypicalPoints RealIntegrals FitPatchData FailureBounds FailurePairs.
From Allard Require Import AllardLocalVarifoldSimilarity AllardLocalIntegralDensity.
From Federer Require Import MeasureScaleIntegral MeasurePushforward SummableRealArithmetic.
From OpenAI2026aer Require Import GluedMinimal GluedJet GluedInitial.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP SummableRealFunctionUP HausdorffMeasure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureNormalized.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variable Q : nat.
Variable frame : mk2_8_2_projections T p q.
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation B y u := (@metric_open_ball R (X m) y u).
Local Notation start U V := (@aer_failure_bounds R m l p q U V).
Local Notation cyl r := (@aer_cylinder R m l 0 p q r).
Local Notation horizontal := (fun z : X n => p (z-0)).
Local Notation vertical := (fun z : X n => q (z-0)).
Local Notation delta f z := (vertical z-f (horizontal z)).
Local Notation mu U V := (@local_varifold_weight R n m U V).
Local Notation variation U V := (@allard_local_total_first_variation R n m U V).

(** Source for [aer_failure_normalized]: blueprint ce:failed,
    eq:ce:physicalparameters. Take the radius s of the original
    fitting disk in the new units to satisfy M = s^J. In
    particular the same smallness threshold applies to all
    the smaller balls in that disk. *)
Definition aer_failure_normalized (J j k : nat) (C0 u a0 b0 h D : R) :=
  forall (U : set (X n)) (V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R),
    open U -> is_local_integral_varifold V -> variation U V U = 0%E ->
    forall r s M, r = 512* s -> 0 < s <= u -> M = s^+J ->
      start U V Q r ->
    forall ell y f, 0 < ell <= s -> N m y <= s ->
      @aer_fit_patch_data R m l T p q 0 U V Q frame r s ell M C0 j J k y f ->
      (exists z, [ /\ measure_support (mu U V) z, cyl r z,
        B y (64* ell) (horizontal z) &
        M*(ell/s)^+j.-1* ell < N l (delta f z) ]) ->
      forall w, N m (y-w) < 30* ell ->
        @aer_failure_pairs R m l T p q 0 U V Q j r a0 b0 h D w ell.
End FailureNormalized.
