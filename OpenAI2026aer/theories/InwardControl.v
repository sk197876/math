(** OpenAI (2026), Lemma 8.1. The collar estimate on an interval of radii. *)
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
From Federer Require Import PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardControl.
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
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Hypotheses (geo : aer_selection_tube k S Xi D true V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Local Notation carrier := (U `&` measure_support weight).
Local Notation back := (aer_chart_lift phi psi Q).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (s rho : X -> R) (u : X -> X).
Hypotheses (ow : open W) (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho).
Variables (d q : nat) (M : R) (f df : R -> R).
Hypotheses (dp : (0 < d)%N) (profile : aer_inward_profile f df M).
Local Notation enter r := (forall x, NT x < r -> Q x).
Local Notation far r := (forall y, S y -> ~ W y -> r^+2 <= s y).
Variables (j : nat) (k1 C t1 : R).
Local Notation J0 := ((2+(m+d.-1))%N%:R:R).
Local Notation kappa := (1/(8*(2*J0+4))).
Hypotheses (surface : @is_euclidean_submanifold R n m j S)
  (reg : norm_class GT GN A psi j)
  (kp : 0 < k1) (kk : k <= k1)
  (centre : @aer_inward_signed_centre R n m j q k1 kappa C t1).
Hypotheses (mn : (0 < m <= n)%N) (qp : (0 < q)%N)
  (origin : A 0) (ub : U (psi 0))
  (den : partial_function_graph (metric_density m weight) (psi 0) (q%:R:R)%:E).
Local Notation charts := (@aer_inward_signed_charts R n m S Q psi M0 j k1).
Variables (K : set X) (r1 : R).
Hypotheses (kw : K `<=` W) (p1 : 0 < r1)
  (inside : enter r1) (local0 : forall r, r <= r1 -> charts r).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation r w := (exp (-w)).
Local Notation a w := (exp (m%:R*w)).
Local Notation t := (fun x : X => s (p x)).
Local Notation z := (fun x : X => N (x-p x)).
Local Notation h r0 := (aer_relative_height carrier t z r0).
Local Notation outer w := (forall y, S y -> ~ K y -> (r w)^+2 <= s y).
Local Notation values := (aer_tube_values V s rho u tube P d (q%:R:R)).
Local Notation estimates := (aer_centre_estimates V S s rho Xi D d).
Local Notation energy w e0 :=
  (int V (fun x => (r w)^+2*(a w*aer_phi d (r w) (s (F x))*ref x)) e0).
Local Notation data C2 := (@aer_inward_bulk_data R n m U V S s d q C2 f).
Variables (DZ : E -> H) (Q0 : R).
Hypotheses (ck : compact K) (ks : K `<=` S) (p4 : (4 <= d)%N)
  (positive : 0 < Q0).
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation plane := (@allard_finite_tangent_projector R n m S).
Local Notation defect y := (IP (DZ y) (plane y)-m%:R).
Local Notation normalized w :=
  (aer_inward_unit (r w) (fun x => defect (psi x)/(Q0*(r w)^+2))).
Local Notation ball r0 := (S `&` [set y | s y < r0^+2]).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation G0 := (@aer_horizontal_test R n m S DZ).
Variable e : R.
Hypotheses (ep : 0 < e) (incl : ball e `<=` K)
  (norm : forall w, r w <= e -> normalized w)
  (grad : forall w, r w <= e -> forall y, S y -> W y -> s y < (r w)^+2 ->
    ON (G0 y) <= Q0 /\ ON (G0 y-plane y) <= Q0*(r w)^+2).


(** Source for [aer_inward_control]: blueprint in:collar and
    eq:in:collarestimates. Use one radius for the derivative
    bounds and for the full split, then apply the interval
    argument to obtain estimates for all smaller radii. *)
Theorem aer_inward_control :
  aer_collar_control V K W s rho u tube P Xi D d q DZ.
Proof.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
apply: (@aer_collar_interval R n m U V S K W k s rho u tube dist P smooth integral
  Xi D d q DZ proper ck ks p4 qp).
move=> d0 D0 C3 B0 [_ _ _ bp] _.
have [d1 [C2 [B2 [L0 [[p2 size one big ln] [large split0]]]]]] :=
  @aer_inward_full_split R n m k S U tube Xi D V P W A Q phi psi M0 C0
    geo chart cq qa cm dc dm s rho u B0 ow dist normal d q M f df dp profile
    j k1 C t1 surface reg kp kk centre mn qp origin ub (ltW bp) den
    K r1 kw p1 inside local0 DZ Q0 C3 ck ks p4 positive.
have low : 0 < Num.min d1 e by rewrite lt_min p2 ep.
have le : Num.min d1 e <= e by rewrite ge_min lexx orbT.
exists (Num.min d1 e),Q0,C2,B2,L0,t1; split.
- by split=> //; exact (ltW positive).
split=> //; split=> //; split.
- move=> y [sy close]; apply: (@incl y); split=> //.
  exact (lt_le_trans close (lerXn2r 2 (ltW low) (ltW ep) le)).
split.
- by move=> w near; exact (@grad w (le_trans near le)).
move=> w A1 H1 E0 R0 M1 J1.
rewrite le_min=> /andP[rr near] out val est Z0 zi.
exact (split0 D0 w A1 H1 E0 R0 M1 J1 Z0 rr out val est zi (@norm w near)).
Qed.
End InwardControl.
