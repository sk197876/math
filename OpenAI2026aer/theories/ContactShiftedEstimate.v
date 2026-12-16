(** OpenAI (2026), proof of Proposition 4.3.
    Apply the signed estimate on a group in the original coordinates. *)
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
From OpenAI2026aer Require Import InwardShiftedVariation InwardHigher InwardSignedCentre
  InwardVerticalSigned InwardOpenSurface InwardOpenVarifold InwardOpenMeasure
  InwardOpenSigned ChartRestriction.
From Federer Require Import NormalConeUP TangentConeUP.
From OpenAI2026aer Require Import InwardShiftedSigns InwardSignedCell
  WeightedImage SignedExcessRates.
From Federer Require Import RealExponentialUP RealExponentialSealed.
From Allard Require Import AllardLocalIntegralDensity.
From OpenAI2026aer Require Import ContactSignedCentre ContactShiftedSigns.
From Federer Require Import RealExponentialLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContactShiftedEstimate.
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
  (Xi : E -> J) (D : E -> H) (curved : bool)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation nu := (measure_pushforward p weight).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D curved).
Local Notation tau := (fun Z => (proj tilt Z + proj ref Z)%E).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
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
Variables (j q : nat) (k1 kappa C t0 b : R).
Hypotheses (surface : @is_euclidean_submanifold R n m j S)
  (reg : norm_class GT GN A psi j)
  (iso : forall v, N (M0 z (I v)) = NT v).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).
Hypotheses (diff : cls ball f j k1) (gauge : aer_inward_normal_gauge S ball f j k1).
Local Notation O := (U `&` (p @^-1` W0)).
Local Notation V0 := (@allard_local_open_restrict R n m U O V).
Local Notation carrier := (U `&` measure_support weight).
Hypotheses (kk : k <= k1) (bn : 0 <= b) (small : 2*k1*b < 1)
  (height : forall x, carrier x -> (psi @` wide) (p x) -> N (x-p x) <= b).
Local Notation signed := (@aer_inward_signed_estimate R m n S nu Ha (proj tilt) (proj ref)).
Hypothesis centre : @aer_contact_signed_centre R n m curved j q k1 kappa C t0.
Local Notation mass := (aer_mass_excess S nu Ha (q%:R:R)).
Local Notation back := (aer_chart_lift phi psi Q).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation rate := (@aer_signed_rate R).
Local Notation big0 := (patch z (4*(5* l))).

(** Source for [aer_contact_shifted_estimate]: blueprint
    eq:ct:child-parameter and eq:sx:signed:conclusion. Apply
    the estimate after changing linear coordinates. When
    the chart is affine and the curvature bound vanishes,
    no smallness of the physical scale is required. *)
Theorem aer_contact_shifted_estimate (rho : set Y -> \bar R) (w : Y -> R) (a e d u c : R) :
  aer_chart_variation S V Q phi psi q rho ->
  aer_inward_signed_weight z l w ->
  (forall x, 3* l/4 <= mdist z x -> w x = 0) ->
  (rho wide <= (c*u)%:E)%E -> (tau big0 <= u%:E)%E ->
  mass (back w) a -> int (proj tilt) (back w) e -> int (proj ref) (back w) d ->
  forall t, t0 <= t -> (1+c)*u <= exp0 (-t)* l^+m ->
    (k1 = 0 \/ l+b <= exp0 (-(kappa*t))) ->
  2*(a/2) <= e/2+C*(d/2)+exp0 (-rate q t)*exp0 (-t)* l^+m.
Proof.
move=> var test off high size ma ie id.
have [sigma [var0 bound]] :=
  @aer_inward_shifted_variation R n m k S U tube Xi D V P W A Q phi psi M0 C0
    (aer_contact_signed_selection geo) chart cq qa cm dc dm z I G l change lp room q rho (c*u) var high.
have est := @aer_contact_shifted_signs R n m k S U tube Xi D curved V P W A Q phi psi M0
  geo chart qa dm z I G l change lp room j q k1 kappa C t0 b surface reg iso
  diff gauge kk bn small height centre sigma var0.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
have mn := measure_pushforward_is_measure p (local_varifold_weight_is_measure integral.1).
have mm := @hausdorff_measure_is_measure R X m.
have md := @aer_weighted_image_measure R (bundle U) X V integral.1.1 F tilt
  (aer_tube_tilt_nonnegative tube).
have ml := @aer_weighted_image_measure R (bundle U) X V integral.1.1 F ref
  (@aer_tube_weight_nonnegative R n m S U Xi D curved).
move=> t large price physical.
have apply0 := @aer_inward_centred_signed R m n z I G l change lp S W A Q phi psi chart qa room
  nu Ha (proj tilt) (proj ref) sigma mn mm md ml q k1 kappa C t0.
case: physical=> [flat|small0]; last exact (apply0 (l+b)
  w a e d u c est test off bound size ma ie id t large price small0).
have est0 : signed sigma g f K q k1 kappa C t0 0 l 0.
  move=> pos inside t1 hi low _.
  exact (est pos inside t1 hi low (or_introl flat)).
exact (apply0 0 w a e d u c est0 test off bound size ma ie id t large price
  (ltW (real_exponential_positive (@RealExponential.laws R) _))).
Qed.
End ContactShiftedEstimate.
