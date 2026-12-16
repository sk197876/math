(** OpenAI (2026), Lemma 7.2. Applying the fitted first moment. *)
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
From Federer Require Import EuclideanCoordinateMetric SummableRealArithmetic.
From Allard Require Import AllardLocalWeightRegularity.
From OpenAI2026aer Require Import FailureSplitRestriction ConfigurationSum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitCentre.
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

Variables (u : E m -> R) (price bound0 : R) (h0 : nat).
Local Notation theta := (fun x : X n => u (plane x)).
Local Notation delta := (fun x : X n => vert x-f (hor x)).
Local Notation cut := (measure_restrict mu0 region).
Local Notation inner := (@euclidean_inner_product R l).
Local Notation int mu1 F0 z := (is_measure_integral mu1 (real_total_integrand F0) z%:E).
Hypotheses (var : allard_local_varifold V)
  (test : @aer_fit_test R m h0 (fun z => price^-1*u z)) (pp : 0 < price)
  (window : forall x, measure_support mu x -> cyl r0 x -> theta x != 0 ->
    U0 x /\ region x)
  (fit : @aer_fit_patch_centre R m l p q 0 U V r0 ell y f h0 bound0)
  (mb : measure_measurable mu0 region).

(** Source for [aer_failure_split_component]: blueprint
    eq:ce:moment. The price compensates for the derivatives
    of a test localised in the smaller ball. *)
Lemma aer_failure_split_component (i : 'I_l) :
    exists z, int cut (fun x => delta x i*theta x) z /\
      `|z| <= price*(bound0*ell*ell^+m).
Proof.
have [I [hi small0]] := @fit i _ test.
exists (price*I); split; last by rewrite normrM (gtr0_norm pp);
  exact (ler_wpM2l (ltW pp) small0).
have mm := local_varifold_weight_is_measure var.
have paid := real_total_integral_scale (measure_restrict_is_measure mm (cyl r0)) price hi.
have same : (fun x : X n => price*(delta x i*(price^-1*theta x))) =
    (fun x : X n => delta x i*theta x).
  by apply: funext=> x; rewrite mulrCA [price*(_*_)]mulrA mulfV ?lt0r_neq0 // mul1r.
rewrite same in paid.
have id : mu0 = measure_restrict mu U0.
  by apply: funext=> B; rewrite allard_local_open_restrict_weight /measure_restrict setIC.
have m0 := mb; rewrite id in m0 *.
have inside : U0 `<=` cyl r0.
  by move=> x ux; exact (aer_failure_window_subset hf ux.1).
have mo := allard_local_weight_borel_measurable var (open_borel_set (aer_tube_open tube)).
have zero x (sx : measure_support mu x) (cx : cyl r0 x) :
    ~ (U0 x /\ region x) -> delta x i*theta x = 0.
  move=> outside; case: (eqVneq (theta x) 0)=> [eqn|nz].
  - by rewrite eqn mulr0.
  by exfalso; exact (outside (@window x sx cx nz)).
apply: (aer_failure_split_crop mm m0).
- by move=> x sx ux out; apply: (zero _ sx (inside _ ux)); move=> [_ ax]; exact: out ax.
apply: (aer_failure_split_trim mm inside mo _ paid).
by move=> x sx cx out; apply: (zero _ sx cx); move=> [ux _]; exact: out ux.
Qed.

(** Source for [aer_failure_split_centre]: blueprint ce:failed.
    Test all components against one fixed vector. This
    bound permits any sign of the individual components. *)
Theorem aer_failure_split_centre (v : E l) :
    exists z, int cut (fun x => inner v (delta x)*theta x) z /\
      z <= l%:R*(N l v*(price*(bound0*ell*ell^+m))).
Proof.
have mm := measure_restrict_is_measure (local_varifold_weight_is_measure geo.2.2.2.2.2.1.1)
  region.
pose F0 := fun (i : 'I_l) (x : X n) => v i*(delta x i*theta x).
have same : (fun x : X n => inner v (delta x)*theta x) = (fun x => \sum_i F0 i x).
  apply: funext=> x; rewrite /inner /euclidean_inner_product big_distrl.
  by apply: eq_bigr=> i _; rewrite /F0 mulrA.
rewrite same.
apply: (@aer_integral_cover_sum R (X n) cut mm l F0).
move=> i; have [z [hz cap]] := aer_failure_split_component i.
exists (v i*z); split; first exact (real_total_integral_scale mm (v i) hz).
apply: (le_trans (ler_norm _)); rewrite normrM.
exact (ler_pM (normr_ge0 _) (normr_ge0 _) (@euclidean_coordinate_norm_bound R l i v) cap).
Qed.
End FailureSplitCentre.
