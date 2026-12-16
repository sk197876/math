(** OpenAI (2026), Lemma 7.2. The mean value inequality for the normal height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom Bilinear HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact EuclideanBallVolume MeasureBasic
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative NearestTube
  ProjectionMass ReferenceWeight TubeTilt SelectionChart BaseDistance InwardChartRadius
  ChartCoordinates InwardDistance InwardDistancePatch InwardDistanceBounds.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import MetricDensities PositiveMetricDensityCarrier MeasureAlmostUP MeasureAlmostBasic
  InnerNearestUP InnerConvex InnerNormTopologyAdapters NormRegularityLocal NormRegularityOperations.
From Federer1959 Require Import NearestPointDisplacements.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import InnerNormInequalities MeasureSupportLaws.
From OpenAI2026aer Require Import FailureTent InitialInfluence TentGeometry CurvaturePower.
From OpenAI2026aer Require Import OpenTube BorelJacobian ChartRestriction InwardOpenSurface LiftCurvature.
From Allard Require Import AllardLocalFirstVariation.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import CriticalManifoldClassLaws EuclideanSubmanifoldUP
  EuclideanRectangularAdjoint NormLinearDomainLaws InnerClosedBallConvex MetricClosedBalls.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedJet GluedMinimal GluedProper
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction MeanHeightBound MeanHeightSup IntegralCauchy FailureHeightMass.
From Allard Require Import AllardFiniteMeanCurvature.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureHeightMean.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (f : E m -> E l) (y : X m) (ell : R).
Local Notation g := (@aer_glued_graph R m l p q 0 f).
Local Notation hor := (fun z : X n => (p (z-0) : X m)).
Local Notation vert := (fun z : X n => (q (z-0) : X l)).
Local Notation gap := (fun z : X n => N l (vert z-f (hor z))).
Local Notation disk t := (@metric_open_ball R (X m) y (t* ell)).
Local Notation S := (g @` disk 79 : set (X n)).
Local Notation S0 := (g @` disk 72 : set (X n)).
Local Notation pn := (@federer1959_nearest_point R n (closure S)).
Local Notation p0 := (@federer1959_nearest_point R n (closure S0)).
Local Notation W := (hor @^-1` disk 72).
Local Notation U1 := (@aer_failure_window R m l p q y (f y) (76* ell) (ell/2)).
Local Notation U0 := (U1 `&` (pn @^-1` W)).
Local Notation K := (@aer_failure_carrier R m l p q y (f y) (74* ell) (ell/4)).
Local Notation cyl r := (@aer_cylinder R m l 0 p q r).
Local Notation patch := (@aer_failure_graph_patch R m l p q f y ell).
Local Notation H := (Hom (E n) (E n)).
Local Notation J := (Hom (E n) H).

Variable U : set (X n).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation V0 := (@allard_local_open_restrict R n m U U0 V).
Local Notation mu0 := (@local_varifold_weight R n m U0 V0).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation core t := (cb m y (t* ell)).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation bundle := (@metric_subset R GB (pi @^-1` U0)).
Local Notation pos := (fun z : bundle => pi (set_val z)).
Local Notation foot := (fun z : bundle => p0 (pos z)).
Local Notation len := (fun z : bundle => N n (pos z-foot z)).
Local Notation base z u := (cb n (g z) u).
Local Notation crowd z u := (foot @^-1` base z u).
Variables (k : R) (tube : @aer_nearest_tube R n m S0 U0 k)
  (Xi : E n -> J) (P : E n -> H).
Local Notation geo := (aer_selection_tube k S0 Xi (fun _ => 0) true V0 P).
Local Notation second z r B := (is_measure_integral (measure_restrict V0 (crowd z r))
  (real_total_integrand (fun v => (len v)^+2)) B%:E).
Local Notation bend := (aer_mean_height_coefficient m%:R k 0).
Local Notation price t M := (2*(1+M)/(omega* t^+m)).

Hypotheses (mp : (0 < m)%N) (ep : 0 < ell)
  (context : geo) (zero : forall z, S0 z -> aer_mean_field Xi z = 0).

(** Source for [aer_failure_height_mean]: blueprint ce:failed,
    after eq:ce:limits. Use the mean value inequality for
    the square of the height. The added constant is its
    integral divided by the m-th power of the radius of
    the fitting disk. The mean curvature vanishes. *)
Theorem aer_failure_height_mean z r B M a t :
    disk 72 z -> 0 < t -> N n (a-g z)+t* ell <= r/2 ->
    measure_support mu0 a -> cb n a (t* ell) `<=` U0 ->
    32* bend*(t* ell)^+2 <= 1 ->
    (forall x, U0 x -> measure_support mu0 x -> 4* k* N n (x-p0 x) <= 1) ->
    measure_measurable V0 (crowd z r) ->
    (V0 (crowd z r) <= (M* ell^+m)%:E)%E ->
    second z r B -> N n (a-p0 a)^+2* ell^+m <= price t M* B.
Proof.
move=> az tp budget sa inside scale thin md mass bi.
have tensor := context.2.1.
have integral := context.2.2.2.2.2.1.
have stationary := context.2.2.2.2.2.2.1.
have mm := measure_restrict_is_measure integral.1.1 (crowd z r).
have bn : 0 <= B.
  apply: (aer_real_integral_nonnegative mm bi).
  apply: (measure_almost_everywhere_mono mm _ (measure_almost_everywhere_true mm))=> v _.
  exact (sqr_ge0 _).
have pos := exprn_gt0 m ep.
have high : B <= 1*(B/ell^+m)* ell^+m by rewrite mul1r divfK ?gt_eqF.
have mean u (su : S0 u) : @allard_is_finite_mean_curvature R n m S0 u 0.
  have ht := @aer_mean_field_value R n m S0 Xi (leq_addr l m) (aer_tube_manifold tube) tensor u su.
  by rewrite (@zero u su) in ht.
have lower x (wx : ob n a (t* ell) x) (sx : measure_support mu0 x) :=
  @thin x (inside x (ltW wx)) sx.
have nil x (_ : ob n a (t* ell) x) (_ : measure_support mu0 x) :
    N n 0^+2 <= 0*(B/ell^+m) by rewrite inner_norm0 expr0n mul0r.
have sub := @aer_failure_height_neighbourhood R m l p q f y ell k tube z r a (t* ell)
  az budget.
have ans := @aer_mean_height_sup R n m U0 V0 S0 k tube integral stationary mp
  a (B/ell^+m) 0 ell t (fun _ => 0) ep tp (divr_ge0 bn (ltW pos)) (lexx _)
  sa inside mean scale lower nil (crowd z r) B M 1 md sub mass bi high.
have paid := ler_wpM2r (ltW pos) ans.
by rewrite -[leRHS]mulrA divfK ?gt_eqF // in paid.
Qed.
End FailureHeightMean.
