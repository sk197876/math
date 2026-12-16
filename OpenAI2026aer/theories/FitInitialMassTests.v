(** OpenAI (2026), Lemma 7.1. Translated tests and compact support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitInitialMassTests.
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

(** Source for [aer_fit_initial_translate]: blueprint ce:fit.
    In units of the initial scale the centre has norm at most
    one. Thus all the translated tests have a common support. *)
Lemma aer_fit_initial_translate (u : E m -> R) (y : E m) :
  @aer_fit_test R m 1%N u -> N m y <= 1 ->
  test (fun x => u (x-y)).
Proof.
move=> [reg off] small.
split.
- move=> x; exact (aer_glued_jet_value reg I).
- move=> x z; have le := @aer_fit_test_distance R m u 0%N 1 ler01 reg (x-y) (z-y).
  by rewrite mul1r opprB addrA subrK in le; rewrite inner_metric_distanceE.
move=> x out; apply: off.
rewrite leNgt; apply/negP=> low; apply: out.
rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
have tri := inner_norm_triangle (IP m) (x-y) y.
rewrite subrK in tri.
apply: le_trans tri _.
by apply: le_trans (lerD (ltW low) small) _; rewrite natr1.
Qed.

(** Source for [aer_fit_initial_base_test]: blueprint eq:ce:typical.
    The approximating tests need not be differentiable. *)
Lemma aer_fit_initial_base_test (f : X m -> R) :
  test f -> compact_test (X m) f.
Proof.
move=> [_ lip off].
apply: (aer_patch_test (@euclidean_closed_metric_ball_compact R m 0 75) _ off).
apply: (@aer_inward_lipschitz_continuous R [the metricType R of X m] f 1 1
  ltr01 ltr01)=> x y.
by rewrite mulr1 mul1r.
Qed.

(** Source for [aer_fit_initial_cutoff]: blueprint eq:ce:typical.
    At aperture one the height on the support is at most
    the length of the projection. A ball of twice the radius
    of the base therefore contains every point of interest. *)
Theorem aer_fit_initial_cutoff :
  exists h : X n -> line,
    [ /\ continuous h,
      forall x, N n x <= 150 -> h x = 1 &
      forall x, 150+1 <= N n x -> h x = 0 ].
Proof.
have [C [cp cut]] := @aer_chart_cutoff_exists R n 0.
have [h [eta [df [reg _ inner outer _]]]] := cut 150 1 (ler0n R 150) ltr01.
have dist (x : X n) : mdist (0 : X n) x = N n x.
  by rewrite inner_metric_distanceE sub0r inner_normN.
exists h; split.
- move=> x; exact (@aer_scalar_continuous_at R n setT h x (norm_class_continuous
    (reg 0%N)) I).
- move=> x small; exact (inner x (ltac:(by rewrite dist))).1.
move=> x big; exact (outer x (ltac:(by rewrite dist))).1.
Qed.

Variables (h : X n -> line) (f : X m -> R).
Local Notation phi := (fun z : GB => h z.1*f (p z.1)).
Hypotheses (proj : plane) (ch : continuous h)
  (outer : forall x, 150+1 <= N n x -> h x = 0) (ok : test f).

(** Source for [aer_fit_initial_bundle_test]: blueprint eq:ce:typical.
    The plane coordinate plays no role in the test. Its
    unrestricted range is compact. *)
Theorem aer_fit_initial_bundle_test : compact_test GB phi.
Proof.
have [_ lip _] := ok.
have cf : continuous (fun x : X n => (f (p x) : line)).
  apply: (@aer_inward_lipschitz_continuous R [the metricType R of X n]
    (fun x => f (p x)) 1 1 ltr01 ltr01)=> x y.
  rewrite mulr1 mul1r; apply: le_trans (lip _ _) _.
  rewrite !inner_metric_distanceE -(linB (hom_linear p)).
  exact (menne_projection_contract proj _).1.
have ck := @grassmann_bundle_point_proper R n m _
  (@euclidean_closed_metric_ball_compact R n 0 (150+1)).
apply: (aer_patch_test ck).
- move=> z; exact (@continuousM R GB (fun v => h v.1) (fun v => f (p v.1)) z
    (@continuous_comp GB (X n) line pi h z
      (@grassmann_bundle_point_continuous R n m z) (@ch (pi z)))
    (@continuous_comp GB (X n) line pi (fun x => f (p x)) z
      (@grassmann_bundle_point_continuous R n m z) (@cf (pi z)))).
move=> z out.
have large : 150+1 <= N n z.1.
  rewrite leNgt; apply/negP=> small; apply: out.
  by rewrite /preimage /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN ltW.
by rewrite (@outer _ large) mul0r.
Qed.
End FitInitialMassTests.
