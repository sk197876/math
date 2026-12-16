(** OpenAI (2026), Theorem 3.1. Restriction to the closed fourfold ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward MeasureRestriction
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate InwardHigher ChartVariation.
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex CoveringFamilyUP.

From OpenAI2026aer Require Import InwardSignedCentre ContactInterior
  ContactCombination ContactFarHeight InwardSignedWeight NearHitRates
  SeparationGroups SeparationScale HeightCoordinates ConfigurationFibre.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealPower.
From mathcomp Require Import finmap cardinality.

From Federer Require Import CompactSupportFunctionUP CompactSupportFunctionLattice
  MeasureBasic RadonMeasureUP RadonCompactScalarIntegral RealSubsetIntegralGraph
  MeasureSubsetIntegral RealExponentialLaws.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import RealMetricBackground StieltjesDistributionFunction.
From OpenAI2026aer Require Import BaseDilation ContactPlacement ContactWeight
  ContactGaussian ContactHeatKernel ContactBorelSource ContactTransfer
  SeparationCoordinateTransport SeparationActionTransfer TotalVariation MassVariation ChartCoordinates ContactGroupAction CompactCoordinates SeparationPullback.
From Federer Require Import MeasureIntegralUniqueness TopologicalBorel
  BorelFamilyBasic.
From OpenAI2026aer Require Import ProjectedArea ProjectedRadon.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedPatch.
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
Local Notation Z0 := (R_n R (n-m)%N).
Local Notation hZ := (@euclidean_inner_productP R (n-m)%N).
Local Notation BZ := (@euclidean_inner_product R (n-m)%N).
Local Notation NZ := (inner_norm hZ).
Local Notation ZV := (Hom Z0 E).
Local Notation oz := (@euclidean_operator_norm R (n-m)%N n).
Local Notation gz := (@euclidean_operator_norm_is_norm R (n-m)%N n).
Local Notation adj := (@euclidean_rectangular_adjoint R (n-m)%N n).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation ob := (@metric_open_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation log0 := (@RealExponential.logarithm R).

Local Notation laws := (@RealExponential.laws R).
Local Notation val0 := (@radon_value R Y).
Local Notation measure := (set Y -> \bar R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation act := (@aer_contact_combination R Y).
Local Notation total := (@aer_contact_total R Y).
Local Notation d0 := (n-m)%N.

Variable k : R.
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
Local Notation patch := (psi @` Q).
Local Notation carrier := (U `&` measure_support weight).
Local Notation pos := (fun x : bundle U => pt (set_val x)).
Local Notation nu := (measure_pushforward p weight).
Local Notation back := (aer_chart_lift phi psi Q).
Local Notation P0 := (coord (proj tilt)).
Local Notation P1 := (coord (proj ref)).
Local Notation M0 := (coord nu).
Local Notation M1 := (coord Ha).
Variables (q : nat) (rho : measure).
Hypothesis var : aer_chart_variation S V Q phi psi q rho.
Variables (y : Y) (l : R).
Local Notation cell := (cb y (4* l)).
Local Notation patch0 := (psi @` cell).
Local Notation unit := (@aer_base_inverse R T y l).
Local Notation push u := (measure_pushforward (unit : Y -> Y) u).
Local Notation price := ((l^+m)^-1).
Local Notation test := (@aer_inward_signed_weight R Y).
Local Notation action := (aer_corrected_excess S nu Ha q%:R (proj tilt)).
Local Notation tau := ((rho cell+(proj tilt patch0+proj ref patch0))%E).
Hypotheses (lp : 0 < l) (room : cell `<=` Q).

(** Source for [aer_signed_patch_variation]: blueprint eq:st:variation.
    Restriction to a closed ball can only decrease the
    total variation on each subset. *)
Lemma aer_signed_patch_variation :
  exists sigma, aer_chart_variation S V cell phi psi q sigma /\
    forall Z, (sigma Z <= rho Z)%E.
Proof.
have sub := subset_trans room qa.
have cc := @euclidean_closed_metric_ball_compact R m y (4* l).
have [C1 [M [_ cm dc dm]]] := aer_chart_derivatives chart.
have [sigma fresh] := aer_chart_variation_exists q geo chart cc sub cm dc dm.
exists sigma; split=> //.
have [mn [rn [mh [rh tv]]]] := var.
have [mn0 [rn0 [mh0 [rh0 tv0]]]] := fresh.
pose cur := fun mu : set X -> \bar R => measure_pushforward (phi : X -> Y) (measure_restrict mu patch0).
have eqn (mu : set X -> \bar R) Z : cur mu Z = coord mu (cell `&` Z).
  by rewrite /cur (aer_compact_coordinate_mass chart sub)
    (aer_compact_coordinate_mass chart qa) setIA (setIidr room).
exact (@aer_separation_restrict_variation R [the metricType R of Y] _ _ rho q%:R
  mn rn mh rh (ler0n R q) tv _ _ sigma mn0 rn0 mh0 rh0 tv0
  (fun Z => cell `&` Z) (fun Z z hz => hz.2) (eqn nu) (eqn Ha)).
Qed.

Variables (kappa C t0 gamma : R).
Local Notation target sigma K := (@aer_inward_signed_estimate R m n S nu Ha
  (proj tilt) (proj ref) sigma phi psi K q k kappa C t0 y l gamma).

(** Source for [aer_signed_patch]: blueprint eq:sx:signed:conclusion.
    The two lifts agree because the test is supported
    in the concentric ball of one quarter the radius. *)
Theorem aer_signed_patch :
  (forall sigma, aer_chart_variation S V cell phi psi q sigma -> target sigma cell) ->
  target rho Q.
Proof.
move=> prove lp0 inside t late small flat w a b sw ia ib.
have [sigma [fresh le]] := aer_signed_patch_variation.
have off x (out : ~ cell x) : w x = 0.
  apply: (aer_inward_signed_zero sw).
  apply: (le_trans (ler_peMl (ltW lp0) (ler1n R 4))).
  by rewrite leNgt; apply/negP=> lt; exact (out (ltW lt)).
have same := @aer_contact_group_lift R n m S W A Q phi psi chart qa cell room w off.
rewrite -same in ia ib.
apply: (prove sigma fresh lp0 (fun z hit => hit) t late _ flat w a b sw ia ib).
exact (le_trans (leeD (le _) (lexx _)) small).
Qed.
End SignedPatch.
