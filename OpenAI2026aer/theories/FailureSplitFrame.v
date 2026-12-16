(** OpenAI (2026), Lemma 7.2. The configuration on a controlled cell. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitFrame.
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

(** Source for [aer_failure_split_frame]: blueprint ce:failed.
    Use the normal gauge of the whole graph. The numerical
    factor 128 allows the configuration at radius 4r. *)
Theorem aer_failure_split_frame a r d :
    0 <= k -> k*ell <= 1/512 -> ell <= 1 -> h <= 1 -> rules ->
    0 < r -> 128*r <= ell -> cb m a (128*r) `<=` K0 ->
    0 <= d <= d1 -> (total (cb m a (128*r)) <= (d*r^+m)%:E)%E ->
    exists (Z : E m -> ZV) (DZ : E m -> Hom (E m) ZV) (u : listQ),
      [ /\ gauge Z DZ, bound DZ, iso Z, normal Z & cfg Z a (4*r) d u ].
Proof.
move=> kn small unit hn law rp width room /andP[dn cap] budget.
have [narrow thin] := @aer_failure_split_thin R m l p q f y ell U V P0 G0 k Q
  kappa C t0 h tube Xi P sigma ep facts kn small hn.
have [cq qa] := aer_failure_chart_compact ch.
have [Z [DZ [_ dg nr iso0 der]]] := aer_failure_chart_normal ch.
have db : bound DZ by move=> y0 ay u v; exact (der _ ay u v).1.
have bd : k*ell <= 1 by lra.
have lists := @aer_excess_configuration_frame R n m true 4 Q qp k A1 B1 t1 C1 tc
  (1/4) d1 Cp Cb S0 U0 W dom K0 chi psi tube Xi (fun _ => 0) V0 P sigma ell Z DZ
  (leq_trans (leqnSn 2) (leqnSn 3)) kn (ltac:(by []))
  law geo chart (aer_failure_chart_open ch) (aer_failure_chart_parameters ch).2
  (aer_failure_chart_range ch) cq qa narrow (aer_failure_chart_class ch)
  (aer_failure_chart_derivatives ch) (aer_failure_chart_reference ch) dg nr iso0 db
  (aer_failure_facts_variation facts) thin ep unit bd.
have rp4 : 0 < 4*r by lra.
have big : 32*(4*r) = 128*r by ring.
have enough : (total (cb m a (128*r)) <= (d*(4*r/2)^+m)%:E)%E.
  apply: (le_trans budget); rewrite lee_fin; apply: (ler_wpM2l dn).
  apply: (lerXn2r m (ltW rp) (ltW (divr_gt0 rp4 (ltr0n R 2)))).
  by rewrite ler_pdivlMr ?ltr0n // mulrC ler_pM2r // ler_nat.
have [u cm] := lists a (4*r) d rp4 (ltac:(by rewrite big))
  (ltac:(by rewrite big)) (introT andP (conj dn cap)) (ltac:(by rewrite big)).
exists Z,DZ,u; split=> // x ux.
have [dx eqn] := @aer_failure_split_image R m l p q f y ell P0 G0 k ch ctrl _
  (aer_tube_range tube ux).
by rewrite (nr _ dx) eqn; exact (aer_tube_normal tube ux).
Qed.

(** Source for [aer_failure_split_contract]: blueprint ce:failed
    and eq:st:gauge. The contraction is only used on a
    common fibre, where the normal frame is fixed. *)
Lemma aer_failure_split_contract (Z : E m -> ZV) z :
    iso Z -> S0 z -> forall x x', p0 x = z -> p0 x' = z ->
    N d0 (height Z x-height Z x') <= N n (x-x').
Proof.
move=> iso0 sz x x' eqn eqn'.
have [dz _] := @aer_failure_split_image R m l p q f y ell P0 G0 k ch ctrl _ sz.
change (N d0 (adj (Z (chi (p0 x))) (x-p0 x)-
  adj (Z (chi (p0 x'))) (x'-p0 x')) <= N n (x-x')).
rewrite eqn eqn' -(linB (hom_linear _)) opprB addrA subrK.
exact (aer_contact_dual_contraction (iso0 _ dz) _).
Qed.
End FailureSplitFrame.
