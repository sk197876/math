(** OpenAI (2026), Lemma 7.2. The set of horizontal positions with two entries. *)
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
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import ComparisonAdaptedProjections.
From OpenAI2026aer Require Import FailureChartCell FailureChartRoom.
From Federer Require Import MeasureApproximateTangentUP PartialFunctionUP.
From Allard Require Import AllardIntegralDensity AllardLocalVarifoldRestriction.
From OpenAI2026aer Require Import FailureWindowPlacement FailureWindowLocal OpenFibreCount
  TypicalPoints InwardFailedEntries DensityCount MatchedEntry FailureSplitHigh.
From OpenAI2026aer Require Import FailureSplitEntry FailureSplitRoom
  FailureSplitMajority FailureSplitFibre ConfigurationFibre CoordinateGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitPairs.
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


Variables (r : R) (d : nat).
Hypotheses (ep : 0 < ell) (geom : patch d k)
  (hf : @aer_failure_window_fit R m l p q f y ell U V r h)
  (facts : @aer_failure_chart_facts R m l p q f y ell U V P0 G0 k Q kappa C t0 h
    tube Xi P sigma).
Local Notation big := (aer_failure_patch_nearest geom).
Local Notation ch := (aer_failure_facts_coordinates facts).
Local Notation ow := (aer_failure_chart_open ch).
Local Notation geo := (aer_failure_facts_selection facts).
Local Notation bad := (cyl r `\` @aer_density_stratum R n m U V Q).
Local Notation ent := (@aer_inward_failed_entry R n m U V T hor bad 1 S U1 K k big).
Local Notation count := (@aer_counted_points R n m U0 V0 P).
Local Notation full := (@aer_density_stratum R n m U0 V0 Q).
Local Notation hi := (@aer_failure_split_high R n m U0 V0 p0 (aer_tube_tilt tube)).
Hypotheses (small : h <= 1/16)
  (slope : forall x, forall dx : U1 x,
    aer_tilt T (aer_tangent_plane (aer_tube_manifold big) (aer_tube_range big dx)) <= 1/32).

Variable B : set (X n).
Local Notation patch0 := (psi @` K0).
Hypotheses (bs : B `<=` patch0)
  (ctrl : @aer_failure_graph_control R m l p q f y ell).

(** Source for [aer_failure_split_bad]: blueprint ce:failed.
    Use properness over the compact chart image. The
    projection on its inverse image lies in the larger
    tube and has Lipschitz constant at most 64 there. *)
Theorem aer_failure_split_bad :
    (Ha (hi B) <= (2*64^+m*32)%:E * D B)%E.
Proof.
have integral := geo.2.2.2.2.2.1.
have stat := geo.2.2.2.2.2.2.1.
have proper := geo.2.2.2.2.2.2.2.1.
have chart := aer_failure_chart_system ch.
have [ck qa] := aer_failure_chart_compact ch.
have cp := aer_chart_compact_image chart ck qa.
have ks : patch0 `<=` S0.
  rewrite -(aer_failure_chart_range ch).
  by move=> _ [z kz <-]; exists z=> //; exact (qa _ kz).
pose L := (U0 `&` measure_support mu0) `&` (p0 @^-1` patch0).
have cl : compact L := proper _ cp ks.
have sub : L `<=` U0 by move=> x [[ux _] _].
have lip : @is_metric_lipschitz_bound R (X n) (X n) L p0 64.
  split; first by rewrite ler0n.
  move=> x z hx hz.
  have ux := sub _ hx; have uz := sub _ hz.
  rewrite (aer_failure_facts_point facts ux) (aer_failure_facts_point facts uz).
  exact ((aer_failure_patch_lipschitz geom).2 _ _ ux.1 uz.1).
have inc : (U0 `&` measure_support mu0) `&` (p0 @^-1` B) `<=` L.
  by move=> x [sx bx]; split=> //; exact (@bs _ bx).
exact (@aer_failure_split_high_price R n m U0 V0 p0 (aer_tube_tilt tube) B L
  (leq_addr l m) (aer_tube_open tube) integral stat cl sub lip
  (aer_tube_tilt_nonnegative tube) inc).
Qed.

Variable j0 : nat.
Variable F0 : X n -> E j0.
Local Notation listQ := ('I_Q -> E j0)%type.
Local Notation hit := (aer_matching_fibre V0 p0 P F0).
Local Notation majority := (aer_majority_configuration V0 p0 P F0 Ha).
Local Notation fibre := (fun z => [set x | p0 x = z] `&` count).

(** Source for [aer_failure_split_pairs]: blueprint ce:failed
    and eq:ce:charge. Pass from a separated pair in
    the list to a pair of counted points on each
    surviving fibre, then return to the large tube. *)
Theorem aer_failure_split_pairs w (u : listQ) e b a b0 c j1 :
    (forall z, B z -> N m (hor z-w) <= 1*ell/16) ->
    (forall z, B z -> forall x y, fibre z x -> fibre z y ->
      N j0 (F0 x-F0 y) <= N n (x-y)) ->
    majority B u e (1/4) -> Ha B = b%:E ->
    (Ha (hi B) <= (b/4)%:E)%E ->
    2*64^+m*(c*ell^+m) <= b/2/2^+m ->
    0 < a -> 12*b0*ell^+j1 <= a ->
    (exists i j, e+a+e <= N j0 (u i-u j)) ->
    @aer_failure_pairs R m l T p q 0 U V Q j1 r 1 b0 c 64 w ell.
Proof.
move=> inside contract many size0 cheap area ap large apart.
pose E0 := B `&` hit u e `&` ~` hi B.
pose A := hor @` E0.
have low : ((b/2)%:E <= Ha E0)%E :=
  aer_failure_split_majority (@hausdorff_measure_is_measure R (X n) m) size0 many cheap.
have on0 z (hz : E0 z) : S0 z.
  have [v kv eqn] := @bs _ hz.1.1.
  rewrite -(aer_failure_chart_range ch) -eqn.
  by exists v=> //; exact ((aer_failure_chart_compact ch).2 _ kv).
have cancel z (hz : E0 z) : g (hor z) = z.
  by have [v _ eqn] := on0 _ hz; rewrite -eqn (aer_failure_graph_origin ctrl v).1.
have actual : A `<=` disk 80.
  move=> _ [z hz <-].
  have [v av eqn] := on0 _ hz; rewrite -eqn (aer_failure_graph_origin ctrl v).1.
  apply: (lt_trans av); by rewrite ltr_pM2r // ltr_nat.
have lg : @is_metric_lipschitz_bound R (X m) (X n) A g 2.
  split; first by rewrite ler0n.
  move=> x z ax az; rewrite !inner_metric_distanceE.
  exact (andP (aer_failure_graph_distances ctrl (actual _ ax) (actual _ az))).2.
have bound := aer_failure_split_projection cancel lg low.
have [ck ku] := aer_failure_patch_compact geom.
have k0 : K `<=` U `&` U1.
  by move=> x hx; split; [exact (aer_failure_window_domain hf (ku _ hx))|exact (ku _ hx)].
have lip : @is_metric_lipschitz_bound R (X n) (X m) K (fun x => hor (pn x)) 64.
  split; first by rewrite ler0n.
  move=> x z kx kz; rewrite inner_metric_distanceE.
  apply: (le_trans (@aer_failure_split_horizontal R m l T p q frame _ _)).
  rewrite -inner_metric_distanceE.
  exact ((aer_failure_patch_lipschitz geom).2 _ _ (ku _ kx) (ku _ kz)).
exists S,U1,K,k,big,A; split=> //.
- by apply: le_trans _ bound; rewrite lee_fin.
move=> _ [z [[bz good] low0] <-].
split; first exact (inside _ bz).
have [x [y0 [cx cy nx ny gap0]]] :=
  aer_failure_split_twins good ap (contract _ bz) apart.
have member := @aer_failure_split_entry R m l T p q frame f y ell U V P0 G0 k Q
  kappa C t0 h tube Xi P sigma r d ep geom hf facts small slope B z.
exists x,y0; split.
- exact (member _ bz low0 cx.1 cx.2 nx).
- exact (member _ bz low0 cy.1 cy.2 ny).
- by rewrite -(aer_failure_facts_point facts cx.2.1) -(aer_failure_facts_point facts cy.2.1)
    cx.1 cy.1.
exact (le_trans large gap0).
Qed.
End FailureSplitPairs.
