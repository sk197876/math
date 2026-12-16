(** OpenAI (2026), Lemma 8.1. The constants for the shifted charts. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  RadialWeights BaseDistance InwardChartRadius InwardCutoffProfile InwardWeightEstimate
  InwardCollarDepth InwardMesh InwardCover InwardCellWeights InwardChartFamily
  InwardFamilyMass InwardAverage ChartVariation InwardDual.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
From OpenAI2026aer Require Import InwardChosen InwardSelection InwardContinuous
  InwardScales InwardBulkScales InwardSmallness InwardLocalDensity SelectionLaws
  DilationMetric.
From Federer Require Import EuclideanBallVolume MeasureSubsetIntegral MetricDensities.
From OpenAI2026aer Require Import InwardBulkCount InwardBundleBulk InwardCellCharts
  InwardSignedCentre CollarConclusion.
From OpenAI2026aer Require Import InwardBulkEstimate InwardMetric.
From Federer Require Import RealExponentialUP RealExponentialSealed.
From OpenAI2026aer Require Import InwardBulkUniform InwardCollar TubeRates CentreEstimates
  RelativeHeight.
From Federer Require Import RealPower.
From OpenAI2026aer Require Import InwardBulkCollar CollarSplit InwardMultiplier.
From OpenAI2026aer Require Import InwardFullSplit CollarInterval CentreExclusion VariationContinuity.
From OpenAI2026aer Require Import InwardControl ChartCoordinates InwardGaugeChart
  InwardSecondTrace.
From Federer Require Import CriticalManifoldClassLaws.
From Federer Require Import PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardControlChart.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Variable k : R.
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation nu := (measure_pushforward p weight).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D true).
Local Notation tau := (fun Z => (proj tilt Z + proj ref Z)%E).
Variables (W : set X) (A : set Y) (phi : E -> T) (psi : T -> E).
Hypotheses (geo : aer_selection_tube k S Xi D true V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N).
Variables (s rho : X -> R) (u : X -> X).
Hypotheses (ow : open W) (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho).
Variables (d q j : nat).
Local Notation J0 := ((2+(m+d.-1))%N%:R:R).
Local Notation kappa := (1/(8*(2*J0+4))).
Hypotheses (jp : (4 <= j)%N) (surface : @is_euclidean_submanifold R n m j S)
  (reg : norm_class GT GN A psi j)
  (mn : (0 < m <= n)%N) (qp : (0 < q)%N)
  (origin : A 0) (ub : U (psi 0))
  (den : partial_function_graph (metric_density m weight) (psi 0) (q%:R:R)%:E).
Variable K : set X.
Hypothesis kw : K `<=` W.
Variables (Z : E -> E) (DZ : E -> H).
Hypotheses (ck : compact K) (ks : K `<=` S) (p4 : (4 <= d)%N)
  (field : is_norm_class_one_field N N setT Z DZ)
  (rad : forall y, S y -> W y -> Z y = rho y *: u y).
Local Notation ball r0 := (S `&` [set y | s y < r0^+2]).
Variable e : R.
Hypotheses (ep : 0 < e) (incl : ball e `<=` K).
Hypothesis signed : forall k1, 0 < k1 -> exists C t1,
    @aer_inward_signed_centre R n m j q k1 kappa C t1.


(** Source for [aer_inward_control_chart]: blueprint in:collar.
    Fix the order required by Theorem 3.1. Choose a common
    curvature constant for the base and the shifted charts
    before invoking that theorem. Both horizontal bounds are
    obtained from the same neighbourhood of the centre. *)
Theorem aer_inward_control_chart :
  aer_collar_control V K W s rho u tube P Xi D d q DZ.
Proof.
have [Q [r1 [cq qa p1 inside frames]]] := @aer_inward_gauge_chart R n m j S W A phi psi
  chart origin jp surface reg.
have [C0 [M0 [_ cm dc dm]]] := aer_chart_derivatives chart.
have [a [b [ap [large bound]]]] := @aer_inward_chart_constants R n m S W U A Q phi psi
  M0 C0 j s rho u (aer_tube_manifold tube) chart cq qa cm dc dm dist normal origin reg.
have [L family] := frames.
pose k1 := Num.max b (Num.max k L).
have bk : b <= k1 by rewrite /k1 le_max lexx.
have kk : k <= k1 by rewrite /k1 !le_max lexx orbT.
have lk : L <= k1 by rewrite /k1 !le_max lexx !orbT.
have kp := lt_le_trans (lt_le_trans ltr01 large) bk.
have [C [t1 centre]] := @signed k1 kp.
have [f [df [M profile]]] := @aer_inward_profile_exists R.
have dp := leq_trans (erefl true : (0 < 4)%N) p4.
have range : 0 < Num.min r1 a by rewrite lt_min p1 ap.
have ra : Num.min r1 a <= r1 by rewrite ge_min lexx.
have rb : Num.min r1 a <= a by rewrite ge_min lexx orbT.
have into x (nx : NT x < Num.min r1 a) : Q x := @inside x (lt_le_trans nx ra).
have charts s0 (le : s0 <= Num.min r1 a) := bound k1 s0 bk (le_trans le rb) (family k1 lk).
have hs := @critical_submanifold_lower_class R n m j 3 S (leq_trans (leqnSn 3) jp) surface.
have [e0 [Q0 [p0 [q0 est]]]] := @aer_inward_horizontal_estimates R m n S W A phi psi
  chart origin hs (norm_class_lower jp reg) U s rho u dist normal Z DZ field rad.
pose e1 := Num.min e e0.
have p2 : 0 < e1 by rewrite /e1 lt_min ep p0.
have ea : e1 <= e by rewrite /e1 ge_min lexx.
have eb : e1 <= e0 by rewrite /e1 ge_min lexx orbT.
have cover : ball e1 `<=` K.
  move=> y [sy small]; apply: (@incl y); split=> //.
  exact (lt_le_trans small (lerXn2r 2 (ltW p2) (ltW ep) ea)).
have use w (le : @RealExponential.exponential R (-w) <= e1) :=
  est _ (introT andP (conj (real_exponential_positive (@RealExponential.laws R) _) (le_trans le eb))).
exact (@aer_inward_control R n m k S U tube Xi D V P W A Q phi psi M0 C0
  geo chart cq qa cm dc dm s rho u ow dist normal d q M f df dp profile
  j k1 C t1 surface reg kp kk centre mn qp origin ub den
  K (Num.min r1 a) kw range into charts DZ Q0 ck ks p4 (lt_le_trans ltr01 q0)
  e1 p2 cover (fun w le => (use w le).1) (fun w le => (use w le).2)).
Qed.
End InwardControlChart.
