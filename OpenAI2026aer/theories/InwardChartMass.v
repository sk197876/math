(** OpenAI (2026), Lemma 8.1. Local variation tests in the physical surface. *)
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
  FunctionLatticeUP CompactSupportFunctionUP CompactSupportFunctionLattice.
From OpenAI2026aer Require Import ChartLocal ChartPullback.
From OpenAI2026aer Require Import CompactPatchTest.

From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral.
From OpenAI2026aer Require Import MassExcess TotalVariation MassVariation.
From OpenAI2026aer Require Import ParametricDivergence.

From Federer Require Import MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  PartialFunctionPreimages PartialFunctionBasic MeasurableFunctionUP BorelFunctionUP BorelFunctionBasic
  TopologicalBorel SummableRealArithmetic.
From OpenAI2026aer Require Import RealIntegrals SignedChartAction VariationTest MassLinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardChartMass.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V).
Local Notation patch := (psi @` K).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r patch)).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Local Notation back := (aer_chart_lift phi psi K).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (ck : compact K) (ka : K `<=` A).
Local Notation line := (real_line_metric R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).


(** Source for [aer_inward_chart_integral]: blueprint eq:in:bulkvariation.
    Both physical measures are finite on the compact patch.
    The lifted integrand is Borel measurable on the ambient
    space, even with zero extension across the chart boundary. *)
Lemma aer_inward_chart_integral (mu : set X -> \bar R) (f : Y -> R) (C : R) :
  is_measure mu -> (forall Z, borel_set Z -> measure_measurable mu Z) ->
  (mu patch < +oo)%E -> 0 <= C -> probe f -> (forall x, `|f x| <= C) ->
  exists a : R, int mu (back f) a.
Proof.
move=> mm bm finite cn kf high.
have cp := aer_chart_compact_image chart ck ka.
have bp := closed_borel_set (compact_closed (@metric_hausdorff R X) cp).
have bf := aer_chart_lift_borel chart ck ka (continuous_borel_function kf.1).
have mf : is_measure_measurable_function mu (partial_function_total (back f : X -> line)).
  constructor.
  - rewrite partial_function_total_domain; exact (measure_almost_everywhere_true mm).
  by move=> Z oz; rewrite partial_function_total_preimage; exact (bm _ (bf Z oz)).
apply: (aer_bounded_supported mm (bm _ bp) finite cn mf).
- by move=> x px; rewrite (aer_chart_lift_on phi f px).
by move=> x out; rewrite (aer_chart_lift_off phi f out).
Qed.

Variables (nu mu : set X -> \bar R).
Hypotheses (mn : is_measure nu) (mm : is_measure mu)
  (bn : forall Z, borel_set Z -> measure_measurable nu Z)
  (bm : forall Z, borel_set Z -> measure_measurable mu Z)
  (fn : (nu patch < +oo)%E) (fm : (mu patch < +oo)%E).
Hypotheses (na : is_measure (coord nu)) (nr : is_radon_measure (coord nu))
  (ma : is_measure (coord mu)) (mr : is_radon_measure (coord mu)).
Variable q : R.
Local Notation M := (aer_mass_action na nr ma mr q).
Local Notation mass := (aer_mass_excess S nu mu q).

(** Source for [aer_inward_chart_mass]: blueprint eq:in:localscalar.
    Identify the two finite integrals with the coordinate action. *)
Lemma aer_inward_chart_mass (f : Y -> R) (C : R) :
  0 <= C -> probe f -> (forall x, `|f x| <= C) ->
  mass (back f) (M f).
Proof.
move=> cn kf high.
have cp := aer_chart_compact_image chart ck ka.
have bp := closed_borel_set (compact_closed (@metric_hausdorff R X) cp).
have ps : patch `<=` S.
  by move=> _ [x kx <-]; exact (norm_coordinate_backward_membership chart (@ka _ kx)).1.
have off x (nx : ~ S x) : back f x = 0.
  by apply: aer_chart_lift_off=> px; exact (nx (ps _ px)).
have [u iu] := aer_inward_chart_integral mn bn fn cn kf high.
have [v iv] := aer_inward_chart_integral mm bm fm cn kf high.
have pair : mass (back f) (u-q*v).
  exists u,v; split=> //.
  exact ((@real_subset_integral_total R X mu S (back f) (back f) v%:E
    (fun _ _ => erefl) off).2 iv).
by rewrite (aer_signed_chart_action mn mm (@bn _ bp) (@bm _ bp) ps na nr ma mr kf pair).
Qed.

Variable rho : set Y -> \bar R.
Hypothesis tv : aer_total_variation M rho.

(** Source for [aer_inward_chart_action_bound]: blueprint eq:in:bulkvariation.
    Normalise on the smaller ball only. This includes the case
    of a test with zero bound. *)
Theorem aer_inward_chart_action_bound (f : Y -> R) (C d : R) (O : set Y) :
  open O -> (rho O <= d%:E)%E -> 0 <= C -> probe f ->
  (forall x, `|f x| <= C) -> real_function_support f `<=` O ->
  exists a, mass (back f) a /\ `|a| <= C*d.
Proof.
move=> op size cn kf high room.
pose g x := f x/C.
have same x : C*g x = f x.
  case: (eqVneq C 0)=> [eqn|ne]; last by rewrite /g mulrC divfK.
  by have le := high x; rewrite eqn ler_norml in le; rewrite eqn mul0r; move/andP: le=> [lo hi]; lra.
have cap x : `|g x| <= 1.
  case: (eqVneq C 0)=> [eqn|ne].
  - by rewrite /g eqn invr0 mulr0 normr0 ler01.
  have cp : 0 < C by rewrite lt_neqAle eq_sym ne cn.
  by rewrite /g normrM normfV (gtr0_norm cp) ler_pdivrMr // mul1r.
have sub : real_function_support g `<=` real_function_support f.
  apply: (@real_function_support_in_closed_set R Y g _ (@real_function_support_closed R Y f)).
  by move=> x out; rewrite /g (real_function_zero_off_support out) mul0r.
have kg : probe g.
  have eqn : g = (fun x => C^-1*f x) by apply: funext=> x; rewrite /g mulrC.
  have nonneg : 0 <= C^-1 by rewrite invr_ge0.
  rewrite eqn.
  exact (function_lattice_scale (@compactly_supported_continuous_functions_lattice R Y)
    nonneg kf).
have le := le_trans (aer_total_variation_test tv op kg cap (subset_trans sub room)) size.
rewrite lee_fin in le.
exists (C*M g); split; last by rewrite normrM (ger0_norm cn); exact (ler_wpM2l cn le).
have pair := aer_inward_chart_mass ler01 kg cap.
have scaled := aer_mass_linear mn mm C 0 pair pair.
rewrite mul0r addr0 in scaled.
move: scaled; congr (mass _ _).
by apply: funext=> x; rewrite mul0r addr0 /aer_chart_lift mulrCA same.
Qed.
End InwardChartMass.
