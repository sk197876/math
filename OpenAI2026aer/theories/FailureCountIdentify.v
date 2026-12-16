(** OpenAI (2026), Lemma 7.2. The prescribed count on every smaller patch. *)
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
From Federer Require Import MetricDensities PositiveMetricDensityCarrier MeasureAlmostUP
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior FailureGraphControl ChartPullback FailureSplitRoom FailureCountPlacement CoordinateGradient ReferenceArea RealIntegrals FailureWindowFit FailureCountReference FailureCountMass FailureCountIntegral FailureCountUnique FailureCountCrop FailureCountTest .
From Federer Require Import LipschitzUP NormMetricScaleContinuity HausdorffClosedCoverAgreement
  BorelRegularMeasureUP CompactSupportFunctionUP RealNormUP NormMetric.
From Federer Require Import RealSubsetIntegralGraph RestrictedIntegralIdentity
  MeasureSubsetIntegral MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureCountIdentify.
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
Variables (P0 G0 : Hom (E m) (E m)) (k : R).
Local Notation A0 := (disk 72).
Local Notation T0 := (@aer_inward_affine R (E m) y P0).
Local Notation T1 := (@aer_inward_inverse R (E m) y G0).
Local Notation chi := (fun z : X n => T1 (hor z)).
Local Notation psi := (fun x : X m => g (T0 x)).
Local Notation dom := (T0 @^-1` A0 : set (X m)).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation K0 := (cb m 0 (70* ell)).
Local Notation data := (@aer_failure_chart_data R m l p q f y ell P0 G0 k).
Local Notation bundle := (@metric_subset R GB (pi @^-1` U0)).
Local Notation F := (fun z : bundle => p0 (pi (set_val z))).
Local Notation proj w := (measure_pushforward F (measure_with_density V0 (real_total_integrand w))).
Local Notation nu := (measure_pushforward p0 mu0).
Local Notation Ha := (@hausdorff_measure R (X n) m).
Local Notation ref Xi := (@aer_tube_weight R n m S0 U0 Xi (fun _ => 0) true).

Local Notation area := (psi @` K0 : set (X n)).
Local Notation HT := (@hausdorff_measure R (X m) m).
Local Notation Y0 := (fun z : X m => (ell^-1 *: (z-y) : X m)).
Local Notation Y1 := (fun z : X m => (ell *: z + y : X m)).
Local Notation H0 := (fun z : X n => Y0 (hor z)).
Local Notation H1 := (fun z : X m => g (Y1 z)).
Local Notation box := (cb m 0 67).
Local Notation core t := (cb m y (t* ell)).
Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation HT0 := (measure_pushforward H0 (measure_restrict Ha area)).
Local Notation int mu1 f0 a := (is_measure_integral mu1 (real_total_integrand f0) a%:E).
Local Notation scaled u := (fun z : X m => u (Y0 (T0 z))).
Local Notation coordinates nu0 := (measure_pushforward chi (measure_restrict nu0 area)).
Local Notation moved u := (aer_chart_lift chi psi K0 (scaled u)).
Hypotheses (ep : 0 < ell) (ch : data)
  (ctrl : @aer_failure_graph_control R m l p q f y ell).
Variables (tube : @aer_nearest_tube R n m S0 U0 k)
  (Xi : E n -> J) (P : E n -> H).
Local Notation geo := (aer_selection_tube k S0 Xi (fun _ => 0) true V0 P).
Local Notation room z a := (ob m (T1 z) (a* ell)).
Local Notation test := (@aer_fit_test R m 1%N).
Local Notation supply a c := (forall v : X m, N m v <= 66 ->
    exists u : X m -> R, [ /\ test u, (forall v0, 0 <= u v0),
      (forall v0, a/4 <= N m (v0-v) -> u v0 = 0),
      (forall v0, ~ box v0 -> u v0 = 0) &
      forall J0, int HT u J0 -> c <= J0 ]).
Variables (Q d : nat) (r h D D0 M : R).
Local Notation win := (@aer_failure_window_fit R m l p q f y ell U V r h).
Local Notation testmass := (@aer_fit_patch_mass R m l p q 0 U V Q r ell y D0).
Local Notation chartvar j0 := (aer_chart_variation S0 V0 K0 chi psi j0).
Hypotheses (context : geo) (var : allard_local_varifold V)
  (geom : patch d k) (win0 : win) (fit : testmass)
  (dp : 0 < D) (hh : h <= 1) (db : D0 <= D) (dd : (3 <= d)%N)
  (jf : jet (disk 80) f d 1 D) (mf : minimal (disk 80) f)
  (volume : (V0 setT <= (M* ell^+m)%:E)%E)
  (height : forall x, U0 x -> measure_support mu0 x -> N n (x-p0 x) <= D* ell).

(** Source for [aer_failure_count_identify]: blueprint ce:failed,
    eq:ce:physicalparameters. Identify the selected integer
    directly on the disk of comparison. The same constant
    suffices at all the centres. *)
Theorem aer_failure_count_identify z a c e j0 rho d0 :
    core 66 z -> 0 < a -> 0 < c -> supply a c ->
    0 <= e -> 2* e*(1+Q%:R) <= 1/4 -> D*(1+M) <= c/4 -> (1+D)^+m <= 1+e ->
    chartvar j0 rho -> (rho (room z a) <= d0%:E)%E ->
    d0 <= e*(1+j0%:R)*(c* ell^+m) -> j0 = Q.
Proof.
move=> zz ap cp available en tiny small growth tv bd near.
have nz : N m (Y0 z) <= 66.
  rewrite inner_normZ (gtr0_norm (ltac:(by rewrite invr_gt0) : 0 < ell^-1))
    mulrC ler_pdivrMr //.
  by move: zz; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
have [u [tu nn off box0 lower]] := @available (Y0 z) nz.
destruct (@aer_failure_count_mass R m l p q f y ell U V P0 G0 k ep ch z a u ap tu off
  Xi P context j0 rho d0 tv bd) as [B [I [bi ii close]]].
have [A [J0 [ai ji price]]] := @fit u tu.
have [lo hi] := @aer_failure_count_reference R m l T p q frame f y ell P0 G0 k ep ch ctrl
  d D u I J0 dd (ltW dp) jf mf nn box0 ii ji.
have mi := @aer_failure_count_trim R m l T p q frame f y ell U V k ep tube d r h u
  geom win0 hh A var box0 ai.
have [kf _ _] := @aer_failure_count_test R m l p q f y ell P0 G0 k ep ch z a u ap tu off.
have move0 := @aer_failure_count_integral R m l T p q frame f y ell U V P0 G0 k ep ch ctrl
  u tube Xi P tu box0 context A B D (M* ell^+m) dp volume height kf.1 mi bi.
have actual := le_trans price (ler_wpM2r (ltW (exprn_gt0 m ep)) db).
exact (@aer_failure_count_unique R j0 Q m e D D M c ell A B I J0 ep cp (lower _ ji)
  en (ltW dp) tiny small growth actual move0 lo hi (le_trans close near)).
Qed.
End FailureCountIdentify.
