(** OpenAI (2026), Lemma 7.2. Separation of the actual configuration. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitList.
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

Variables (Z : E m -> ZV) (DZ : E m -> Hom (E m) ZV) (u : listQ).
Hypotheses (da : dom a) (at0 : N m (T0 a-y) <= 32*ell)
  (dz : gauge Z DZ) (der : bound DZ) (isom : iso Z) (nr : normal Z)
  (configuration : cfg Z a (4*r) level u).

Local Lemma split_list_error (x z : R) : x <= z -> x+z+x <= 3*z.
Proof. by move=> le; lra. Qed.

(** Source for [aer_failure_split_list]: blueprint ce:failed
    and eq:ce:charge. The signed moment test precludes a
    single cluster. Keep the area of the same configuration
    ball for the projection argument. *)
Theorem aer_failure_split_list :
    small -> exists b1,
      [ /\ Ha patch0 = b1%:E, low*(4*r)^+m <= b1 &
        exists i j, eps+t+eps <= N d0 (u i-u j) ].
Proof.
move=> big.
have [cp kn bp _ pp] := aer_failure_split_scales budget.
have [rp _ _ width thin] := aer_failure_split_margins budget.
have [_ _ kr _] := aer_failure_split_narrow budget.
have [tp _ size0 cap] := aer_failure_split_tolerance budget.
destruct (aer_excess_configuration_mass configuration)
  as [b1 [v1 [vol size1 meas value limits]]].
exists b1; split=> //; first exact (andP size1).1.
apply: contrapT=> out.
have close i j : N d0 (u i-u j) <= 3*t.
  have le : N d0 (u i-u j) < eps+t+eps.
    rewrite ltNge; apply/negP=> high; apply: out; by exists i,j.
  exact (le_trans (ltW le) (split_list_error size0)).
destruct (@aer_failure_split_cutoff R m l T p q frame f y ell U V P0 G0 k Q
  kappa C t0 h tube Xi P sigma ep ctrl facts a r r0 d rp width at0 thin geom hf
  delta price h0 erefl test) as [theta [scaled unit plateau window]].
destruct (@aer_excess_configuration_moments R n m A1 S0 U0 V0 P psi d0 Q qp
  C1 (1/4) Cp Cb (Z1 Z) a (4*r) level u configuration p1 p1p valid)
  as [w [moment wn root]].
have hp := ltW (mulr_gt0 (mulr_gt0 cp bp) ep).
have positive : 0 < b1.
  apply: lt_le_trans _ (andP size1).1.
  have av : 0 < low by rewrite mulr_gt0 ?invr_gt0 //; exact (euclidean_unit_ball_volumeE R m).2.
  exact (mulr_gt0 av (exprn_gt0 m (mulr_gt0 (ltr0n R 4) rp))).
have one : 1 <= p1 := le_trans (ler1n R 2) (ltW p1p).
destruct (@aer_failure_split_single R m l T p q frame f y ell U V P0 G0 k Q
  kappa C t0 h tube Xi P sigma ep ctrl facts a r r0 d rp geom hf qp Z u eps b1
  isom (aer_excess_configuration_majority configuration) vol DZ t kn da kr dz der
  nr close theta price (C0*b^+2) h0 var scaled pp unit plateau window fit meas
  p1 (Cp p1) level v1 w positive value moment one tp wn hp root cap) as [x [x0 high]].
have bound0 := le_trans big high; rewrite lee_fin in bound0.
have below := aer_failure_split_strict budget x0 (andP size1).2 (andP limits).2.
by rewrite ltNge bound0 in below.
Qed.
End FailureSplitList.
