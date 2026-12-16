(** OpenAI (2026), Lemma 8.1. The signed estimate on an individual covering ball. *)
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

From Federer Require Import CoveringFamilyUP EuclideanClosedBallCompact
  RealExponentialUP RealExponentialSealed.
From OpenAI2026aer Require Import InwardAffine InwardRecentre InwardSignedWeight
  SignedExcessRates InwardSignedEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardSignedCell.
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

Variables (nu mu D0 Lambda : set Y -> \bar R) (sigma : set X -> \bar R).
Hypotheses (mn : is_measure nu) (mm : is_measure mu)
  (md : is_measure D0) (ml : is_measure Lambda).
Variable q : nat.
Local Notation mass := (aer_mass_excess S nu mu (q%:R:R)).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation in0 := (@aer_inward_affine_room R m z P G l change lp).
Local Notation bar := (cb 0 (4* l)).
Local Notation patch := (map1 @` bar).
Local Notation old := (psi @` (ob z (4*(5* l)))).
Local Notation tau Z := ((D0 Z+Lambda Z)%E).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation rate := (@aer_signed_rate R).
Variables (varkappa kappa C t0 gamma : R).
Local Notation signed := (@aer_inward_signed_estimate R m n S nu mu D0 Lambda sigma
  base map1 D q varkappa kappa C t0 0 l gamma).


(** Source for [aer_inward_centred_integral]: blueprint eq:in:bulksigned.
    Halving the test halves both of the nonnegative charges. *)
Lemma aer_inward_centred_integral (M : set Y -> \bar R) f b :
  is_measure M -> int M f b -> int M (fun y => f y/2) (b/2).
Proof.
move=> mm0 test.
have same : (fun y => f y/2) = (fun y => 2^-1*f y) by apply: funext=> y; rewrite mulrC.
by rewrite same [b/2]mulrC; exact (real_total_integral_scale mm0 _ test).
Qed.

(** Source for [aer_inward_centred_mass]: blueprint eq:in:bulksigned. *)
Lemma aer_inward_centred_mass f b :
  mass f b -> mass (fun y => f y/2) (b/2).
Proof.
move=> test.
have scaled := aer_mass_linear mn mm (2^-1) 0 test test.
rewrite mul0r addr0 mulrC in scaled.
move: scaled; congr (mass _ _).
by apply: funext=> y; rewrite mul0r addr0 mulrC.
Qed.

(** Source for [aer_inward_centred_charge]: blueprint eq:in:bulksigned.
    The two energy measures are measured in the ambient space.
    Set inclusion suffices to compare the changed and original balls. *)
Lemma aer_inward_centred_charge t u c :
  (sigma bar <= (c*u)%:E)%E -> (tau old <= u%:E)%E ->
  (1+c)*u <= exp0 (-t)* l^+m ->
  (sigma bar + tau patch <= (exp0 (-t)* l^+m)%:E)%E.
Proof.
move=> var bound high.
have sub : patch `<=` old.
  move=> _ [x bx <-]; exists (T x)=> //.
  have qx := in0.2 x (ltW (in0.1 _ bx)).
  apply: (lt_trans qx); move: lp; lra.
have energy := le_trans (leeD (measure_mono md sub) (measure_mono ml sub)) bound.
apply: (le_trans (leeD var energy)); rewrite -EFinD lee_fin.
by rewrite mulrDl mul1r addrC in high.
Qed.

(** Source for [aer_inward_centred_signed]: blueprint eq:in:bulksigned.
    Use Theorem 3.1 in the chart centred at the covering point.
    The factor two used to normalise the weight is restored
    when summing over the cover. *)
Theorem aer_inward_centred_signed (w : X -> R) (a b d u c : R) :
  signed -> aer_inward_signed_weight z l w ->
  (forall x, 3* l/4 <= mdist z x -> w x = 0) ->
  (sigma bar <= (c*u)%:E)%E -> (tau old <= u%:E)%E ->
  mass (back w) a -> int D0 (back w) b -> int Lambda (back w) d ->
  forall t, t0 <= t -> (1+c)*u <= exp0 (-t)* l^+m -> gamma <= exp0 (-(kappa*t)) ->
  2*(a/2) <= b/2+C*(d/2)+exp0 (-rate q t)*exp0 (-t)* l^+m.
Proof.
move=> theorem0 weight off var bound ma ib id t low high physical.
have room : bar `<=` D by move=> x bx; exact (ltW (in0.1 _ bx)).
have size := aer_inward_centred_charge var bound high.
have test := @aer_inward_centred_weight R m z P G l change lp w weight off.
apply: (aer_inward_signed_physical theorem0 lp room low size physical test).
- rewrite (@aer_inward_centred_lift R m n z P G l change lp S W A K phi psi chart ka qk w weight).
  exact (aer_inward_centred_mass ma).
- rewrite (@aer_inward_centred_lift R m n z P G l change lp S W A K phi psi chart ka qk w weight).
  exact (aer_inward_centred_integral md ib).
rewrite (@aer_inward_centred_lift R m n z P G l change lp S W A K phi psi chart ka qk w weight).
exact (aer_inward_centred_integral ml id).
Qed.
End InwardSignedCell.
