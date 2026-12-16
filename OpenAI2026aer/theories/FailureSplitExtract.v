(** OpenAI (2026), Lemma 7.2. Separated entries give the required pairs. *)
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
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior.
From OpenAI2026aer Require Import FailureChartFacts FailureWindowFit FailureGraphControl
  FailurePairs TiltBlock ShapeTrace.
From Federer Require Import TensorUP Bilinear LipschitzUP.
From Federer Require Import MeasureBasic EuclideanBallVolume BorelRegularMeasureUP
  RadonBorelRegularity RadonSupport.
From OpenAI2026aer Require Import CountIntegral WeightedImage BundleIntegrals
  FailureLocalMass FailureSplitRoom FailureSplitWeight.
From Federer Require Import RealNormUP.
From OpenAI2026aer Require Import FailureGraphRoom FailureGraphShift FailureSplitBump.
From Federer Require Import NormalConeUP RealPower.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import ComparisonAdaptedProjections.
From OpenAI2026aer Require Import HeightCoordinates ContactDual FailureSplitGauge
  FailureSplitScalar FailureSplitMoment NormalList.
From OpenAI2026aer Require Import FailureSplitFibre ConfigurationFibre DensityCount
  TypicalPoints MatchedEntry.
From OpenAI2026aer Require Import FailureSplitPairs FailureSplitCharge FailureSplitFrame
  FailureSplitHigh ContactCombination.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitExtract.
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
Variables (Q : nat) (kappa C t0 h : R).
Variables (tube : @aer_nearest_tube R n m S0 U0 k)
  (Xi : E n -> J) (P : E n -> H) (sigma : set (X m) -> \bar R).
Local Notation D := (proj (aer_tube_tilt tube)).
Local Notation Lambda := (proj (ref Xi)).

Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation pos := (fun z : bundle => pi (set_val z)).
Local Notation len := (fun x : X n => N n (x-p0 x)).
Local Notation E0 := (fun z : bundle => (len (pos z))^+2).
Local Notation foot := (fun z : bundle => chi (F z)).
Local Notation mass := (measure_pushforward foot
  (measure_with_density V0 (real_total_integrand E0))).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation grow := ((Q%:R+1)*omega*2^+m).
Hypotheses (ep : 0 < ell) (ctrl : @aer_failure_graph_control R m l p q f y ell)
  (facts : @aer_failure_chart_facts R m l p q f y ell U V P0 G0 k Q kappa C t0 h
    tube Xi P sigma).
Local Notation ch := (aer_failure_facts_coordinates facts).
Local Notation geo := (aer_failure_facts_selection facts).
Variables (a : X m) (r r0 : R) (d : nat).
Hypotheses (rp : 0 < r) (room : 128*r <= ell)
  (at0 : N m (T0 a-y) <= 32*ell) (small : h*ell <= r/4)
  (geom : patch d k)
  (hf : @aer_failure_window_fit R m l p q f y ell U V r0 h).
Local Notation cell := (ob m a (4*r)).
Local Notation region := (p0 @^-1` (psi @` cell)).
Local Notation piece := (cb m a (r/2)).
Local Notation c := (T0 a).
Local Notation plane := (fun x : X n => ell^-1 *: (hor x-y)).
Local Notation tn := (ell^-1 *: (c-y)).
Local Notation change := (aer_failure_chart_change ch).
Local Notation aft := (aer_inward_affineK y change).
Local Notation back := (aer_inward_inverseK y change).
Local Notation d0 := (n-m)%N.
Local Notation ZV := (Hom (E d0) (E n)).
Local Notation oz := (@euclidean_operator_norm R d0 n).
Local Notation adj := (@euclidean_rectangular_adjoint R d0 n).
Local Notation B d := (@euclidean_inner_product R d).
Local Notation Z1 Z := (fun x : X n => adj (Z (chi x))).
Local Notation height Z := (aer_height_coordinates S0 (Z1 Z)).
Local Notation iso Z :=
  (forall z, dom z -> forall v w, B n (Z z v) (Z z w) = B d0 v w).
Local Notation bound DZ :=
  (forall z, dom z -> forall u v, N n (DZ z u v) <= k*N m u*N d0 v).
Local Notation gauge Z DZ := (is_norm_class_one_field (N m) oz dom Z DZ).
Local Notation normal Z :=
  (forall x, U0 x -> range (Z (chi (p0 x))) (x-p0 x)).
Variable qp : (0 < Q)%N.
Local Notation listQ := ('I_Q -> E d0)%type.

Local Notation delta := (fun x : X n => vert x-f (hor x)).
Local Notation pow := (@real_power R).
Variables (Z : E m -> ZV) (u : listQ) (eps b1 : R).
Local Notation u0 := (u (Ordinal qp)).
Local Notation c0 := (q (Z a u0)).
Local Notation dist := (fun x => aer_list_distance qp u (height Z x)).
Local Notation patch0 := (psi @` cell).
Local Notation hit := (aer_matching_fibre V0 p0 P (height Z)).
Local Notation maj := (aer_majority_configuration V0 p0 P (height Z) Ha).
Hypotheses (isom : iso Z) (many : maj patch0 u eps (1/4)) (vol : Ha patch0 = b1%:E).
Variables (w : X m) (t b0 c1 D1 : R) (j0 : nat).
Local Notation big := (aer_failure_patch_nearest geom).
Local Notation hi := (@aer_failure_split_high R n m U0 V0 p0 (aer_tube_tilt tube)).
Local Notation coord m0 :=
  (measure_pushforward (chi : X n -> X m) (measure_restrict m0 (psi @` K0))).
Local Notation total := (@aer_contact_total R (X m) sigma (coord D) (coord Lambda)).
Hypotheses (near0 : N m (y-w) < 30*ell) (centre : cb m (T1 w) (ell/512) a)
  (wide : ell/512+128*r <= ell/8) (short : 128*r*(1+1) <= ell/512)
  (hn : h <= 1/16)
  (slope : forall x, forall dx : U1 x,
    aer_tilt T (aer_tangent_plane (aer_tube_manifold big) (aer_tube_range big dx)) <= 1/32).

(** Source for [aer_failure_split_extract]: blueprint ce:failed,
    eq:ce:charge. Project the surviving fibres to the
    horizontal plane, retaining both density defects. *)
Theorem aer_failure_split_extract :
    (total (cb m a (128*r)) <= D1%:E)%E ->
    2*64^+m*32*D1 <= b1/4 -> 2*64^+m*(c1*ell^+m) <= b1/2/2^+m ->
    0 < t -> 12*b0*ell^+j0 <= t ->
    (exists i j, eps+t+eps <= N d0 (u i-u j)) ->
    @aer_failure_pairs R m l T p q 0 U V Q j0 r0 1 b0 c1 64 w ell.
Proof.
move=> budget cheap area tp high apart.
have [large _ _] := @aer_failure_split_large R m l p q f y ell P0 G0 k ep ch w a r
  near0 centre rp wide.
have inside v := @aer_failure_split_inside R m l p q f y ell P0 G0 k ep ch w a r
  near0 centre rp wide short v.
have bs : patch0 `<=` (psi @` K0).
  by move=> _ [v hv <-]; exists v=> //; exact (inside v hv).1.
have low := @aer_failure_split_bad R m l p q f y ell U V P0 G0 k Q kappa C t0 h
  tube Xi P sigma d geom facts patch0 bs.
have tilt0 := @aer_failure_split_tilt R m l p q f y ell U V P0 G0 k Q kappa C t0 h
  tube Xi P sigma facts a r rp large.
have cost : (Ha (hi patch0) <= (b1/4)%:E)%E.
  apply: (le_trans low).
  have pos : (0 <= (2*64^+m*32 : R)%:E)%E by rewrite lee_fin !mulr_ge0 ?ler0n ?exprn_ge0.
  apply: (le_trans (lee_wpmul2l pos (le_trans tilt0 budget))).
  by rewrite -EFinM lee_fin.
apply: (@aer_failure_split_pairs R m l T p q frame f y ell U V P0 G0 k Q kappa C t0 h
  tube Xi P sigma r0 d ep geom hf facts hn slope patch0 bs ctrl d0 (height Z)
  w u eps b1 t b0 c1 j0 _ _ many vol cost area tp high apart).
- by move=> _ [v hv <-]; rewrite (aer_failure_graph_origin ctrl (T0 v)).1;
    exact (inside v hv).2.
move=> z hz x x' cx cy.
have sz : S0 z.
  have [v kv eqn] := bs _ hz; rewrite -(aer_failure_chart_range ch) -eqn.
  by exists v=> //; exact ((aer_failure_chart_compact ch).2 _ kv).
exact (@aer_failure_split_contract R m l p q f y ell U V P0 G0 k Q kappa C t0 h
  tube Xi P sigma ctrl facts Z z isom sz x x' cx.1 cy.1).
Qed.
End FailureSplitExtract.
