(** OpenAI (2026), Lemma 8.1. Localization of the variation tests. *)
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
From OpenAI2026aer Require Import InwardDual InwardChartMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardLocalTest.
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
Variables (s : X -> R) (r : R) (z : Y) (l : R).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation small := (cb z l).
Local Notation cell := (ob z l).
Local Notation wide := (ob z (2* l)).
Local Notation room := (ob z (5* l)).
Local Notation test := (@aer_inward_continuous R X S s r).
Variables (theta : Y -> R) (g : X -> R).
Local Notation f := (fun x : Y => theta x*g (psi x)).


(** Source for [aer_inward_lift_product]: blueprint eq:in:bulkvariation.
    Only values on the chart patch enter the product. *)
Lemma aer_inward_lift_product : back f = (fun y => back theta y*g y).
Proof.
apply: funext=> y.
case: (pselect (patch y))=> py; last first.
  by rewrite !(aer_chart_lift_off _ _ py) mul0r.
rewrite !(aer_chart_lift_on _ _ py).
by move: py=> [x kx <-]; rewrite (norm_coordinate_cancel chart (@ka x kx)).
Qed.

Hypotheses (lp : 0 < l) (wideK : wide `<=` K)
  (inside : forall x, wide x -> s (psi x) < r^+2)
  (ct : continuous (fun x => (theta x : line)))
  (tn : forall x, 0 <= theta x <= 1)
  (off : forall x, l <= mdist z x -> theta x = 0)
  (cg : test g).

(** Source for [aer_inward_local_test]: blueprint eq:in:bulkvariation.
    The original multiplier is continuous only inside the
    open ball in the reference surface. First restrict to
    a larger cell there, then extend the product by zero. *)
Theorem aer_inward_local_test :
  probe f /\ real_function_support f `<=` room.
Proof.
have zero x (out : ~ small x) : f x = 0.
  have far : l <= mdist z x by rewrite leNgt; apply/negP=> lt; apply: out; exact: ltW.
  by rewrite (@off x far) mul0r.
split; last first.
  have support := @real_function_support_in_closed_set R Y f small
    (@metric_closed_ball_closed R Y z l) zero.
  move=> x hx; apply: (le_lt_trans (support x hx)).
  by move: lp; lra.
have near x (sx : small x) : nbhs x wide.
  have wx : mdist z x < 2* l by apply: (le_lt_trans sx); move: lp; lra.
  exact (open_nbhs_nbhs (conj (@metric_open_ball_open R Y z (2* l)) wx)).
apply: (@aer_chart_test_extension R Y wide small f
  (@euclidean_closed_metric_ball_compact R m z l) near _ zero).
pose I := @metric_subset R Y wide.
pose take := (set_val : I -> Y).
have ci := @metric_subset_inclusion_continuous R Y wide.
have index (i : I) : wide (take i) := set_valP i.
have ax (i : I) := @ka _ (@wideK _ (index i)).
have into (i : I) := (norm_coordinate_backward_membership chart (ax i)).1.
have cp : continuous (fun i : I => (psi (take i) : X)).
  move=> i; exact (continuous_comp (ci i)
    (@aer_euclidean_class_continuous R m n A psi (take i)
      (norm_class_continuous (norm_coordinate_class_backward chart)) (ax i))).
have cb0 := @cg [the topologicalType of I] _ cp into (fun i => @inside _ (index i)).
move=> i; exact (@continuousM R I (fun i => theta (take i)) (fun i => g (psi (take i))) i
  (continuous_comp (ci i) (@ct (take i))) (cb0 i)).
Qed.

(** Source for [aer_inward_local_size]: blueprint eq:in:bulkvariation.
    The supremum norm of the multiplier is needed only on the
    original cell. *)
Lemma aer_inward_local_size (b : R) :
  0 <= b -> (forall x, cell x -> `|g (psi x)| <= b) ->
  forall x, `|f x| <= b.
Proof.
move=> bn high x.
case: (ltP (mdist z x) l)=> dx; last by rewrite (@off x dx) mul0r normr0.
have [lo hi] := andP (tn x).
rewrite normrM (ger0_norm lo).
exact (le_trans (ler_piMl (normr_ge0 _) hi) (high x dx)).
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

Variable rho : set Y -> \bar R.
Hypothesis tv : aer_total_variation M rho.

(** Source for [aer_inward_local_action]: blueprint eq:in:bulkvariation.
    Pair a partitioned multiplier with the physical mass defect
    and bound its value by the enlarged coordinate variation. *)
Theorem aer_inward_local_action (b d : R) :
  (rho room <= d%:E)%E -> 0 <= b -> (forall x, cell x -> `|g (psi x)| <= b) ->
  exists a, mass (fun y => back theta y*g y) a /\ `|a| <= b*d.
Proof.
move=> size bn0 cap.
have [kf support] := aer_inward_local_test.
rewrite -aer_inward_lift_product.
exact (@aer_inward_chart_action_bound R m n S W A K phi psi chart ck ka nu mu mn mm
  bn bm fn fm na nr ma mr q rho tv f b d room (@metric_open_ball_open R Y z (5* l))
  size bn0 kf (aer_inward_local_size bn0 cap) support).
Qed.
End InwardLocalTest.
