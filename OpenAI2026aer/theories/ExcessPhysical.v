(** OpenAI (2026), Lemma 5.1. The exceptional set supplied by the tube. *)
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
  SelectionChart CompactCoordinates CoordinateGradient ContactFarBundle
  SelectionMeasure ChartPullback HeightCoordinates NormalList ContactFarOpen
  ContactFarIntegral ContactFarChart.
From Federer Require Import MeasureRestriction RadonCompactCoverCountablyMeasurable
  CountablyMeasurableUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalLimitStationary AllardRadonMeasures
  AllardWeakTopology.
From Federer Require Import MeasureDensityUP MeasureDensityNullSets MeasureBasic
  MeasureAlmostBasic RadonSupport RadonCompactScalarIntegral
  RadonBorelRegularity CompactSupportFunctionUP.
From Federer Require Import CoveringFamilyUP MeasureBinaryAddition.
From OpenAI2026aer Require Import ContactFarHeight ContactSmallRoom
  ContactCombination TotalVariation ChartVariation InwardSignedWeight.
From Federer Require Import EuclideanLebesgueDimensions InnerConvex.
From OpenAI2026aer Require Import ChartCoordinates ReferenceArea ContactInterior
  ContactMassOrder ContactFarChart InwardHigher ExcessProjection
  ExcessSheetSplit ExcessChartSplit ExcessProtection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessPhysical.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Variable k : R.
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H) (curved : bool)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D curved).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A).
Local Notation area := (psi @` Q).
Local Notation carrier := (U `&` measure_support weight).
Local Notation pos := (fun x : bundle U => pt (set_val x)).
Local Notation cut g B := (measure_pushforward F
  (measure_restrict (measure_with_density V (real_total_integrand g)) B)).

Local Notation nu := (measure_pushforward p weight).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation total rho := (@aer_contact_total R Y rho (coord (proj tilt)) (coord (proj ref))).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation cost := (M+2*M^+2*k^+2).
Local Notation loss a := (2*(64:R)^+m*(M*a)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).

(** Source for [aer_excess_physical_split]: blueprint ex:bottom,
    eq:ex:bottom-density. The chart and the projection act
    with uniform Lipschitz bounds on the subsets used here. *)
Theorem aer_excess_physical_split (j q : nat) (a C : R) (rho : set Y -> \bar R) :
    (m <= n)%N -> (0 < q)%N -> (2 <= j)%N ->
    is_inner_convex A -> norm_class GT GN A psi j -> cls A psi j k ->
    aer_contact_interior_reference A psi k ->
    (forall z, A z -> k*NT z <= 1/6) ->
    (forall x, carrier x -> k*N (x-p x) <= 1/16) ->
    aer_chart_variation S V Q phi psi q rho ->
    0 < a -> M*a <= 1 -> (M*a)*K <= 1 -> cost <= C ->
    @aer_excess_split R m (coord nu) (coord Ha) rho
      (coord (proj tilt)) (coord (proj ref)) q%:R C (loss a) a.
Proof.
move=> mn qp jp convex reg high base narrow height
  [mn0 [rn [mh [rh tv]]]] ap small scale cc.
have [surface [tensor [dh [flat [_ [integral [station [proper smooth]]]]]]]] := geo.
have metric := aer_contact_interior_reference_metric base.
have [C0 [M0 [_ cm dc dm]]] := aer_chart_derivatives chart.
have cp := aer_chart_compact_image chart cq qa.
have ps : area `<=` S.
  by move=> _ [x qx <-]; exact (norm_coordinate_backward_membership chart (@qa _ qx)).1.
have fb := aer_reference_area_finite chart cq qa cm dc dm.
have lip := @aer_excess_projection R m n S U W A phi psi V k tube M0 C0 j
  chart dc dm jp convex reg high metric narrow Q qa height.
have volume := @aer_excess_volume R m n S U W A phi psi k tube M0 j
  chart dm jp convex reg high metric narrow Q qa.
have lp : 0 < M*a := mulr_gt0 (exprn_gt0 _ (ltr0n R 2)) ap.
have [S1 [S2 [[b1 s1] [b2 s2] count pay good]]] :=
  @aer_excess_sheet_split R n m S U k tube surface mn Xi D curved tensor dh flat
    V integral proper area cp ps P smooth q (M*a) 64 qp lp (ltr0n R 64) station lip fb.
have [[mt [rt _]] [[mc [rc _]] _]] :=
  @aer_contact_chart_energy_laws R n m k S U tube Xi D curved V P
    W A Q phi psi geo chart cq qa setT (open_borel_set openT).
have order := @aer_contact_mass_variation_order R Y (coord nu) (coord Ha) rho q%:R
  mn0 rn mh rh (ler0n R q) tv.
have [E0 [be _ paid signed]] :=
  @aer_excess_chart_split R n m S W A Q phi psi chart cq qa nu (proj tilt) (proj ref)
    rho q a K cost (loss a) mn0 rn mh rh (aer_total_measure tv) (aer_total_radon tv)
    mt rt mc rc order volume S1 S2 ap small scale b1 s1 b2 s2 count pay good.
apply: (@aer_excess_split_increase R m (coord nu) (coord Ha) rho
  (coord (proj tilt)) (coord (proj ref)) q%:R cost (loss a) a C mc cc).
by exists E0.
Qed.
End ExcessPhysical.
