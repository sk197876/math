(** OpenAI (2026), Lemma 8.1. The variation in the centred chart. *)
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
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate ChartVariation InwardAverage InwardRecentre
  InwardAffine InwardRecentreMass InwardOpenChart.
From OpenAI2026aer Require Import ChartCoordinates.
From Federer Require Import InnerConvex CoveringFamilyUP MeasureRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardShiftedVariation.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Variable k : R.
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation nu := (measure_pushforward p weight).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D true).
Local Notation tau := (fun Z => (proj tilt Z + proj ref Z)%E).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Hypotheses (geo : aer_selection_tube k S Xi D true V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Variables (z : Y) (I G : Hom T T) (l : R).
Hypotheses (change : @aer_inward_change R T NT I G) (lp : 0 < l).
Local Notation loc := (aer_inward_affine z I).
Local Notation inv := (aer_inward_inverse z G).
Local Notation f := (fun x => psi (loc x)).
Local Notation g := (fun y => inv (phi y)).
Local Notation wide := (ob z (5* l)).
Local Notation ball := (ob 0 (33* l/8)).
Local Notation K := (cb 0 (41* l/10)).
Local Notation bar := (cb 0 (4* l)).
Local Notation W0 := (W `&` (g @^-1` ball)).
Local Notation base := (S `&` W0).
Hypothesis room : wide `<=` Q.
Local Notation leg := (@aer_inward_shifted_ball R m z I G l change lp).
Local Notation region := (@aer_inward_shifted_surface R m n S W A phi psi chart
  z I G l change lp (subset_trans room qa)).

(** Source for [aer_inward_shifted_chart]: blueprint eq:in:bulksigned.
    The same parametrisation gives a chart on the old base and
    a chart covering the entire new base. *)
Lemma aer_inward_shifted_chart :
  is_norm_coordinate_system GN GT S W0 ball g f 2%N.
Proof.
have [_ _ image [cf cg ran _ inv0]] := region.
by constructor.
Qed.

Variable q : nat.

(** Source for [aer_inward_shifted_variation]: blueprint eq:in:localscalar
    and eq:in:bulksigned. In the new coordinates the variation
    on the fourfold closed ball is bounded by the variation
    on the old fivefold open ball. *)
Theorem aer_inward_shifted_variation (rho : set Y -> \bar R) (d : R) :
  aer_chart_variation S V Q phi psi q rho -> (rho wide <= d%:E)%E ->
  exists sigma, aer_chart_variation S V K g f q sigma /\ (sigma bar <= d%:E)%E.
Proof.
move=> [na [nr [ma [mr vt]]]] bound.
have [_ _ ck kb _] := leg.
have ch0 := aer_inward_shifted_chart.
have [C1 [M1 [_ cm1 dc1 dm1]]] := aer_chart_derivatives ch0.
have [sigma var] := aer_chart_variation_exists q geo ch0 ck kb cm1 dc1 dm1.
exists sigma; split=> //.
have [na1 [nr1 [ma1 [mr1 vt1]]]] := var.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
have [mn [mm [bn [bm [fn [fm _]]]]]] :=
  @aer_inward_patch_measures R m n S W A phi psi chart C0 M0 cm dc dm
    U k tube V Q P cq qa integral proper smooth.
exact (@aer_inward_recentred_variation R m n z I G l change lp S W A Q phi psi chart qa room
  nu Ha rho sigma cq mn mm bn bm fn fm na nr ma mr na1 nr1 ma1 mr1 q%:R vt vt1 d bound).
Qed.
End InwardShiftedVariation.
