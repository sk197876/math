(** OpenAI (2026), Lemma 8.1. The bulk estimates in logarithmic coordinates. *)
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
From Federer Require Import PartialFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardBulkCollar.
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
Variables (s rho : X -> R) (u : X -> X) (B0 : R).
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
  (origin : A 0) (ub : U (psi 0)) (bn : 0 <= B0)
  (den : partial_function_graph (metric_density m weight) (psi 0) (q%:R:R)%:E).
Local Notation control := (@aer_inward_height_control R n m S U Xi D V s B0).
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


(** Source for [aer_inward_bulk_collar]: blueprint eq:in:bulkvariation
    and eq:in:bulksigned. In logarithmic coordinates the variable
    h is the actual relative height. The bounds on the height
    and curvature come from the estimates at the centre. *)
Theorem aer_inward_bulk_collar :
  exists r0 delta B1 C1,
    [ /\ 0 < r0 <= 1, 0 < delta, 2 <= B1, 1 <= C1 &
      forall C2 D0 C3 w A1 H1 E0 R0 M1 J1 Z0,
        C1 <= C2 -> r w <= r0 -> h (r w) <= delta -> outer w ->
        values w A1 H1 E0 R0 M1 J1 -> estimates D0 C3 B0 w A1 H1 -> energy w Z0 ->
        data C2 B1 t1 w E0 Z0 ].
Proof.
have [r0 [delta [B1 [C1 [/andP[rp0 r01] small bp c1 apply0]]]]] :=
  @aer_inward_bulk_uniform R n m k S U tube Xi D V P W A Q phi psi M0 C0
    geo chart cq qa cm dc dm s rho u B0 ow dist normal d q M f df dp profile
    j k1 J0 C t1 surface reg kp kk centre mn qp origin ub bn den.
exists (Num.min r0 r1),delta,B1,C1; split=> //.
- by rewrite lt_min rp0 p1 ge_min r01.
move=> C2 D0 C3 w A1 H1 E0 R0 M1 J1 Z0 limit.
rewrite le_min=> /andP[rr near] height outside
  [_ _ _ _ [te _ _ _]] [_ _ _ [/andP[dp0 d1] _ _ _] high] tz.
have rp := real_exponential_positive laws (-w).
have ap := real_exponential_positive laws (m%:R*w).
have one : a w*(r w)^+m = 1.
  have same := aer_exponential_radius_power m rp.
  rewrite (real_logarithm_exponential laws) opprK in same.
  by rewrite same mulVf ?(gt_eqF (exprn_gt0 m rp)).
have into : enter (r w).
  by move=> x nx; exact (@inside x (lt_le_trans nx near)).
have away : far (r w).
  move=> x sx out; exact (@outside x sx (fun kx => out (@kw _ kx))).
have cost : control (h (r w)) (r w).
  move=> x cx sx.
  have [bound fine] := high x cx.1 sx.
  exact (conj (fine cx.2).1 bound).
exact (apply0 _ _ _ _ _ C2 (andb_true_intro (conj dp0 height)) d1
  (andb_true_intro (conj rp rr)) (ltW ap) one into away cost (@local0 _ near) te tz limit).
Qed.
End InwardBulkCollar.
