(** OpenAI (2026), Lemma 7.2. Pairing against a single cluster. *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitPoint.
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

Local Lemma split_point_fractions (w : R) :
    0 <= w -> w/1024+w/16 <= w/8.
Proof. by move=> wp; lra. Qed.

Local Lemma split_point_twice (x y1 v w : R) :
    x/2 <= y1+v -> v <= w -> x <= 2*(y1+w).
Proof. by move=> ab bc; lra. Qed.

(** Source for [aer_failure_split_vertical]: blueprint ce:failed.
    Compare vertical displacement with the vertical
    projection of the nearest displacement. *)
Lemma aer_failure_split_vertical x v :
    U0 x -> N l (delta x-q v) <= len x/1024+N n (x-p0 x-v).
Proof.
move=> ux.
have [z az graph] := aer_tube_range tube ux.
have on0 : disk 80 (hor (p0 x)).
  rewrite -graph (aer_failure_graph_origin ctrl z).1.
  apply: (lt_trans az); by rewrite ltr_pM2r // ltr_nat.
have on1 : disk 80 (hor x).
  rewrite subr0; apply: (lt_trans ux.1.1); by rewrite ltr_pM2r // ltr_nat.
have eqn : f (hor (p0 x)) = vert (p0 x).
  by rewrite -graph (aer_failure_graph_origin ctrl z).1 (aer_failure_graph_origin ctrl z).2.
have same : delta x-q v = f (hor (p0 x))-f (hor x)+q (x-p0 x-v).
  rewrite eqn !subr0 !(linB (hom_linear q)).
  by rewrite addrA [(q (p0 x)-_)+(q x-_)]addrAC
    [q (p0 x)+_]addrC subrK.
have slope0 := aer_failure_graph_change_height ctrl on0 on1.
have bd := @aer_failure_split_horizontal R m l T p q frame (p0 x) x.
rewrite -[p0 x-x]opprB inner_normN in bd.
rewrite same; apply: (le_trans (inner_norm_triangle (IP l) _ _)).
apply: lerD; last exact (menne_projection_contract (mk2_8_2_projections_menne frame) _).2.
apply: (le_trans slope0); rewrite div1r mulrC.
by apply: (ler_wpM2r _ bd); rewrite invr_ge0 ler0n.
Qed.

Variables (Z : E m -> ZV) (DZ : E m -> Hom (E m) ZV) (u : listQ) (t : R).
Local Notation u0 := (u (Ordinal qp)).
Local Notation c0 := (q (Z a u0)).
Local Notation dist := (fun x => aer_list_distance qp u (height Z x)).
Hypotheses (kn : 0 <= k) (da : dom a) (kr : k*(4*r) <= 1/16)
  (dz : gauge Z DZ) (der : bound DZ) (isom : iso Z) (nr : normal Z)
  (close : forall i j, N d0 (u i-u j) <= 3*t).

(** Source for [aer_failure_split_cluster]: blueprint ce:failed.
    Transfer all nearest entries to the frame at a,
    paying for the variation of that frame with a
    fraction of the actual height. *)
Theorem aer_failure_split_cluster x :
    U0 x -> region x -> N l (delta x-c0) <= len x/8+(dist x+3*t).
Proof.
move=> ux [v hv graph].
have [dx _] := @aer_failure_split_image R m l p q f y ell P0 G0 k ch ctrl _
  (aer_tube_range tube ux).
have id : chi (p0 x) = v by rewrite -graph (aer_failure_graph_origin ctrl (T0 v)).1 aft.
have width : k*N m (chi (p0 x)-a) <= 1/16.
  apply: le_trans _ kr; apply: (ler_wpM2l kn).
  by rewrite id -inner_metric_distanceE metric_sym; exact (ltW hv).
have cmp := @aer_failure_split_gauge R m n d0 dom k Z DZ kn
  (aer_failure_chart_parameters ch).2 dz der isom _ a (x-p0 x) dx da width
  (@nr x ux) u0.
have [j0 [eqn _]] := aer_list_nearest qp u (height Z x).
have tri := inner_norm_triangle (IP d0) (height Z x-u j0) (u j0-u0).
rewrite addrA subrK -eqn in tri.
have le : N n (x-p0 x-Z a u0) <= len x/16+(dist x+3*t).
  apply: (le_trans cmp); rewrite lerD2l.
  exact (le_trans tri (lerD (lexx _) (close j0 (Ordinal qp)))).
apply: (le_trans (aer_failure_split_vertical (Z a u0) ux)).
apply: (le_trans (lerD (lexx _) le)).
rewrite addrA lerD2r.
exact (split_point_fractions (inner_norm_nonnegative (IP n) _)).
Qed.

(** Source for [aer_failure_split_point]: blueprint ce:failed.
    The estimate is valid at every support point in the
    cell. Only the averaged error uses the configuration
    theorem. *)
Theorem aer_failure_split_point x (z theta : R) :
    U0 x -> measure_support mu0 x -> region x ->
    1 <= z -> 0 < t -> 0 <= theta <= 1 ->
    (len x)^+2*theta <= 2*(B l c0 (delta x)*theta+
      h*ell*(4*t+t/pow t z*pow (dist x) z)).
Proof.
move=> ux sx rx z1 tp tn0.
have low : len x <= gap x.
  by rewrite (aer_failure_facts_point facts ux); exact (aer_failure_patch_gap geom ux.1).
have high : gap x <= 2*len x.
  by rewrite (aer_failure_facts_point facts ux); exact
    (@aer_failure_graph_height R m l T p q frame f y ell ctrl x d k ep geom ux.1).2.
have cap := aer_failure_window_height hf ux.1 ((aer_failure_facts_support facts ux).1 sx).
have dn : 0 <= dist x := inner_norm_nonnegative (IP d0) _.
have epos := addr_ge0 dn (ltW (mulr_gt0 (ltr0n R 3) tp)).
have pair := @aer_failure_split_pairing R l (len x) (h*ell) (dist x+3*t) theta c0
  (delta x) (inner_norm_nonnegative (IP n) _) low high cap epos
  (aer_failure_split_cluster ux rx) tn0.
have hn := le_trans (inner_norm_nonnegative (IP l) _) cap.
rewrite [(_/2)*theta]mulrAC in pair.
have cost := ler_wpM2l hn (aer_failure_split_young z1 tp dn).
exact (split_point_twice pair cost).
Qed.
End FailureSplitPoint.
