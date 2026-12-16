(** OpenAI (2026), Lemma 8.1. Local variation in the chart at a covering centre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear
  TangentConeUP EuclideanSubmanifoldUP NormDifferentialLocal.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import OperatorCalculus ChartCoordinates CoordinateGradient
  FieldLocalisation ShapeTrace VariationContinuity.

From Federer Require Import RealMetricBackground MetricSubsetBackground MetricClosedBalls
  CompactSupportFunctionUP CompactSupportFunctionLattice.
From OpenAI2026aer Require Import ChartLocal ChartPullback.
From OpenAI2026aer Require Import CompactPatchTest.

From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral.
From OpenAI2026aer Require Import MassExcess TotalVariation MassVariation.
From OpenAI2026aer Require Import ParametricDivergence.

From Federer Require Import MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  PartialFunctionBasic MeasurableFunctionUP BorelFunctionUP BorelFunctionBasic
  TopologicalBorel SummableRealArithmetic.
From OpenAI2026aer Require Import RealIntegrals SignedChartAction VariationTest MassLinear.

From Federer Require Import CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import InwardAffine InwardRecentre InwardChartMass VariationOpen.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardRecentreMass.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hA).
Local Notation NX := (inner_norm_real_norm hA).
Local Notation NY := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation cb := (@metric_closed_ball R X).
Local Notation ob := (@metric_open_ball R X).
Local Notation probe := (@compactly_supported_continuous_functions R X).
Variables (z : X) (P G : Hom E E) (l : R).
Hypotheses (change : @aer_inward_change R E N P G) (lp : 0 < l).
Local Notation T := (aer_inward_affine z P).
Local Notation U := (aer_inward_inverse z G).
Local Notation TK := (aer_inward_affineK z change).
Local Notation UK := (aer_inward_inverseK z change).
Local Notation D := (cb 0 (41* l/10)).
Local Notation B := (ob 0 (41* l/10)).
Local Notation Q := (ob z (5* l)).
Variables (S W : set Y) (A K : set X) (phi : V -> E) (psi : E -> V).
Hypotheses (chart : is_norm_coordinate_system NY NX S W A phi psi 2%N)
  (ka : K `<=` A) (qk : Q `<=` K).
Local Notation base := (fun y => U (phi y)).
Local Notation map1 := (fun x => psi (T x)).
Local Notation back := (aer_chart_lift phi psi K).
Local Notation lift := (aer_chart_lift base map1 D).

Local Notation patch := (psi @` K).
Local Notation patch1 := (map1 @` D).
Local Notation coord r :=
  (measure_pushforward (phi : Y -> X) (measure_restrict r patch)).
Local Notation coord1 r :=
  (measure_pushforward (base : Y -> X) (measure_restrict r patch1)).
Variables (nu mu : set Y -> \bar R) (rho sigma : set X -> \bar R).
Hypotheses (ck : compact K) (mn : is_measure nu) (mm : is_measure mu)
  (bn : forall Z, borel_set Z -> measure_measurable nu Z)
  (bm : forall Z, borel_set Z -> measure_measurable mu Z)
  (fn : (nu patch < +oo)%E) (fm : (mu patch < +oo)%E).
Hypotheses (na : is_measure (coord nu)) (nr : is_radon_measure (coord nu))
  (ma : is_measure (coord mu)) (mr : is_radon_measure (coord mu))
  (na1 : is_measure (coord1 nu)) (nr1 : is_radon_measure (coord1 nu))
  (ma1 : is_measure (coord1 mu)) (mr1 : is_radon_measure (coord1 mu)).
Variable q : R.
Local Notation M := (aer_mass_action na nr ma mr q).
Local Notation M1 := (aer_mass_action na1 nr1 ma1 mr1 q).
Hypotheses (tv : aer_total_variation M rho) (tv1 : aer_total_variation M1 sigma).
Local Notation in0 := (@aer_inward_affine_room R m z P G l change lp).
Local Notation bar := (cb 0 (4* l)).
Local Notation scaled := (T @^-1` A).


(** Source for [aer_inward_recentred_domain]: blueprint eq:in:bulksigned.
    The enlarged ball has compact closure in the changed chart. *)
Lemma aer_inward_recentred_domain :
  [ /\ is_norm_coordinate_system NY NX S W scaled base map1 2%N,
       compact D, D `<=` scaled, patch1 `<=` patch & patch1 `<=` S ].
Proof.
have inside x (dx : D x) := @qk _ (in0.2 _ dx).
split.
- exact (@aer_inward_coordinate_system R E V N (inner_norm hB) NX NY
    z P G change A psi W phi S 2%N chart).
- exact (@euclidean_closed_metric_ball_compact R m _ _).
- move=> x dx; exact (@ka _ (inside _ dx)).
- by move=> _ [x dx <-]; exists (T x)=> //; exact (inside _ dx).
move=> _ [x dx <-].
exact (norm_coordinate_backward_membership chart (@ka _ (inside _ dx))).1.
Qed.

(** Source for [aer_inward_recentred_action]: blueprint eq:in:bulksigned.
    Compare the two actions on the same physical test function.
    This argument does not change the normalisation of mass. *)
Lemma aer_inward_recentred_action (g : X -> R) :
  probe g -> (forall x, `|g x| <= 1) -> real_function_support g `<=` B ->
  M1 g = M (fun x => g (U x)).
Proof.
move=> test cap sub.
have [level cd da _ ps] := aer_inward_recentred_domain.
have bp := closed_borel_set (compact_closed (@metric_hausdorff R Y)
  (aer_chart_compact_image level cd da)).
have [kf _] := @aer_inward_inverse_test R m z P G l change lp g test sub.
have pair := @aer_inward_chart_mass R m n S W A K phi psi chart ck ka nu mu mn mm
  bn bm fn fm na nr ma mr q (fun x => g (U x)) 1 ler01 kf (fun x => cap (U x)).
have off x (out : ~ D x) : g x = 0.
  apply: real_function_zero_off_support=> hit; apply: out; exact (ltW (sub _ hit)).
rewrite -(@aer_inward_affine_lift R m n z P G l change lp S W A K phi psi chart ka qk g off) in pair.
exact (aer_signed_chart_action mn mm (@bn _ bp) (@bm _ bp) ps na1 nr1 ma1 mr1 test pair).
Qed.

(** Source for [aer_inward_recentred_variation]: blueprint eq:in:localscalar
    and eq:in:bulksigned. Use the open-set formula for total
    variation before passing to the fourfold closed ball. *)
Theorem aer_inward_recentred_variation (d : R) :
  (rho Q <= d%:E)%E -> (sigma bar <= d%:E)%E.
Proof.
move=> bound.
apply: (le_trans (measure_mono (aer_total_measure tv1) in0.1)).
apply: (aer_total_variation_open tv1 (@metric_open_ball_open R X 0 (41* l/10)))=> g kg cap sub.
have [kf sf] := @aer_inward_inverse_test R m z P G l change lp g kg sub.
rewrite (aer_inward_recentred_action kg cap sub).
have high := aer_total_variation_test tv (@metric_open_ball_open R X z (5* l))
  kf (fun x => cap (U x)) sf.
by have := le_trans high bound; rewrite lee_fin.
Qed.
End InwardRecentreMass.
