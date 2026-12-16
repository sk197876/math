(** OpenAI (2026), Lemma 7.2. The selected cell gives separated pairs. *)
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
From Federer Require Import MeasureBasic EuclideanBallVolume BorelFamilyBasic
  BorelRegularMeasureUP RadonBorelRegularity RadonSupport RadonMeasureUP.
From OpenAI2026aer Require Import CountIntegral WeightedImage BundleIntegrals
  TotalVariation MassVariation ContactCombination ContactFarChart CompactCoordinates
  FailureChartRoom.
From Federer Require Import NormalConeUP NormCoordinateTangent.
From OpenAI2026aer Require Import InwardSignedCentre ConfigurationEstimates HeightCoordinates
  ExcessConfigurationLaw ExcessConfigurationFrame FailureSplitCharge FailureSplitRoom
  ContactDual FailureSplitGauge.
From OpenAI2026aer Require Import FailureSplitBounds FailureSplitBump FailureSplitRegion
  FailureSplitSingle.
From OpenAI2026aer Require Import FailureSplitFrame FailureSplitList FailureSplitExtract.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitArgument.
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
Variables (Q : nat) (kappa C t0 C0 b : R).
Local Notation h := (C0*b).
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
Local Notation coord r :=
  (measure_pushforward (chi : X n -> X m) (measure_restrict r (psi @` K0))).
Local Notation total := (@aer_contact_total R (X m) sigma (coord D) (coord Lambda)).
Local Notation chart := (aer_failure_chart_system ch).
Local Notation charge := (fun Z => (sigma Z + (D (psi @` Z) + Lambda (psi @` Z)))%E).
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
Variables (qp : (0 < Q)%N) (A1 B1 t1 C1 tc d1 : R) (Cp Cb : R -> R).
Local Notation rules := (@aer_excess_configuration_rules R n m Q qp k A1 B1 t1 C1 tc
  (1/4) d1 Cp Cb).
Local Notation cfg Z := (@aer_excess_configuration R n m A1 S0 U0 V0 P psi d0 Q qp
  C1 (1/4) Cp Cb (Z1 Z)).
Local Notation listQ := ('I_Q -> E d0)%type.

Variables (a : X m) (r0 : R) (d e h0 : nat).
Variables (D0 v gamma delta price p1 : R).
Local Notation r := (delta*ell).
Local Notation t := (gamma*b*ell).
Local Notation level := (D0*b^+2).
Local Notation eps := (C1*(4*r)*Num.sqrt level).
Local Notation cell := (ob m a (4*r)).
Local Notation patch0 := (psi @` cell).
Local Notation region := (p0 @^-1` patch0).
Local Notation piece := (cb m a (r/2)).
Local Notation low := (A1^-1*omega).
Local Notation top := (A1*omega).
Local Notation area := (low*(4*delta)^+m/2/2^+m/(2*64^+m)).
Local Notation bounds := (@aer_failure_split_bounds R m l Q C0 k C1 (Cp p1) D0 v
  low top d1 price gamma delta ell b e).
Local Notation small := ((v/4*b^+2*ell^+2*r^+m)%:E <= mass piece)%E.
Local Notation gallery :=
  (forall z : E m, N m z <= 68 ->
    exists u : E m -> R, [ /\ @aer_fit_test R m h0 (fun x => price^-1*u x),
      (forall x, 0 <= u x <= 1),
      (forall x, N m (x-z) <= delta -> u x = 1) &
      forall x, 2*delta <= N m (x-z) -> u x = 0 ]).
Hypotheses (geom : patch d k)
  (hf : @aer_failure_window_fit R m l p q f y ell U V r0 h)
  (var : allard_local_varifold V)
  (fit : @aer_fit_patch_centre R m l p q 0 U V r0 ell y f h0 (C0*b^+2))
  (test : gallery) (budget : bounds) (ap : 0 < A1)
  (p1p : 2 < p1) (valid : m%:R*(1/2-1/p1) < 1).
Variables (w : X m).
Local Notation big := (aer_failure_patch_nearest geom).
Hypotheses (law : rules) (near0 : N m (y-w) < 30*ell)
  (slope : forall x, forall dx : U1 x,
    aer_tilt T (aer_tangent_plane (aer_tube_manifold big) (aer_tube_range big dx)) <= 1/32).

(** Source for [aer_failure_split_argument]: blueprint ce:failed
    and eq:ce:charge. Apply the configuration theorem, exclude
    a single cluster, and project the remaining good fibres. *)
Theorem aer_failure_split_argument :
    cb m (T1 w) (ell/512) a -> small ->
    (total (cb m a (128*r)) <= (level*r^+m)%:E)%E ->
    @aer_failure_pairs R m l T p q 0 U V Q e r0 1 (gamma/12) area 64 w ell.
Proof.
move=> centre large paid.
have [_ kn _ _ _] := aer_failure_split_scales budget.
have [rp short wide width _] := aer_failure_split_margins budget.
have [unit ke _ hn] := aer_failure_split_narrow budget.
have [cap _ cheap] := aer_failure_split_smallness budget.
have [tp _ _ _] := aer_failure_split_tolerance budget.
have [sub ka at0] := @aer_failure_split_large R m l p q f y ell P0 G0 k ep ch w a r
  near0 centre rp wide.
have da := (aer_failure_chart_compact ch).2 _ ka.
have h1 : h <= 1 by apply: le_trans hn _; rewrite div1r invf_le1 ?ltr0n ?ler1n.
destruct (@aer_failure_split_frame R m l p q f y ell U V P0 G0 k Q kappa C t0 h
  tube Xi P sigma ep ctrl facts qp A1 B1 t1 C1 tc d1 Cp Cb a r level
  kn ke unit h1 law rp width sub cap paid) as [Z [DZ [u [dz der isom nr configuration]]]].
destruct (@aer_failure_split_list R m l T p q frame f y ell U V P0 G0 k Q
  kappa C t0 C0 b tube Xi P sigma ep ctrl facts qp A1 C1 d1 Cp Cb a r0 d e h0
  D0 v gamma delta price p1 geom hf var fit test budget ap p1p valid Z DZ u
  da at0 dz der isom nr configuration large) as [b1 [vol low0 apart]].
have fourth := ler_wpM2r (ltac:(by rewrite invr_ge0 ler0n) : (0:R) <= 4^-1) low0.
have half : low*(4*r)^+m/2/2^+m <= b1/2/2^+m.
  apply: ler_wpM2r; first by rewrite invr_ge0 exprn_ge0 ?ler0n.
  by apply: ler_wpM2r=> //; rewrite invr_ge0 ler0n.
exact (@aer_failure_split_extract R m l T p q frame f y ell U V P0 G0 k Q kappa C t0 h
  tube Xi P sigma ep ctrl facts a r r0 d rp geom hf Z u eps b1 isom
  (aer_excess_configuration_majority configuration) vol w t (gamma/12) area
  (level*r^+m) e near0 centre wide short hn slope paid
  (le_trans cheap fourth) (le_trans (aer_failure_split_size budget) half)
  tp (aer_failure_split_separation budget) apart).
Qed.
End FailureSplitArgument.
