(** OpenAI (2026), Lemma 6.2. The unit chart in the tilt integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal topology normedtype lra ring.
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
  SelectionChart CompactCoordinates CoordinateGradient ContactFarBundle.
From Federer Require Import MeasureRestriction RadonCompactCoverCountablyMeasurable
  CountablyMeasurableUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  RealPower CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP
  EuclideanLebesgueDimensions MeasureScaleIntegral StieltjesDistributionFunction SummableRealArithmetic
  BorelFamilyBasic RadonBorelRegularity.
From OpenAI2026aer Require Import BaseDilation SeparationDilation ContactPlacement
  ContactWeight ContactCell ContactFarChart ContactCombination ExcessProjection
  RealIntegrals WeightedImage GaussianKernel ContactBorelSource SelectionMeasure ChartPullback ContactFarIntegral FluxTiltBundle.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import MeasureDensityUP MeasureDensityNullSets RadonSupport
  RadonCompactScalarIntegral CompactSupportFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxTiltUnit.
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
Local Notation patch := (psi @` Q).
Local Notation carrier := (U `&` measure_support weight).
Local Notation pos := (fun x : bundle U => pt (set_val x)).
Variables (y : Y) (l : R).
Hypothesis lp : 0 < l.
Local Notation dil := (@aer_base_dilation R T y l).
Local Notation unit := (@aer_base_inverse R T y l).
Local Notation Q0 := ((unit : Y -> Y) @` Q).
Local Notation phi0 := (fun z : E => unit (phi z)).
Local Notation psi0 := (fun z : T => psi (dil z)).
Local Notation back := (aer_chart_lift phi0 psi0 Q0).
Local Notation push := (fun mu : set Y -> \bar R => measure_pushforward (unit : Y -> Y) mu).
Local Notation price := ((l^+m)^-1).
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).
Local Notation val0 := (@radon_value R Y).

(** Source for [aer_flux_unit_patch]: blueprint eq:st:scaling.
    The rescaled chart has the same image on the patch. *)
Lemma aer_flux_unit_patch : psi0 @` Q0 = patch.
Proof.
apply/seteqP; split.
- move=> _ [_ [u qu <-] <-]; exists u=> //.
  by rewrite (aer_base_inverseK y lp).
by move=> _ [u qu <-]; exists (unit u); [exists u | rewrite (aer_base_inverseK y lp)].
Qed.

(** Source for [aer_flux_unit_tilt]: blueprint eq:pk:flux-weight.
    In the unit chart the Gaussian test of the tilt
    is the integral against the original varifold,
    divided by the m-th power of the chart scale. *)
Theorem aer_flux_unit_tilt (f : Y -> line) :
    continuous f ->
    int (fun z => price*(back f (F z)* tilt z)) (price* val0 (push (coord (proj tilt))) f).
Proof.
move=> cf.
have sys := aer_base_coordinate_system y lp chart.
have cp : compact Q0 := continuous_compact
  (continuous_subspaceT (@aer_separation_inverse_continuous R m y l lp)) cq.
have sub : Q0 `<=` dil @^-1` A.
  by move=> _ [u qu <-]; rewrite /preimage /= (aer_base_inverseK y lp); exact (@qa _ qu).
have src := @aer_flux_tilt_bundle R n m k S U tube Xi D curved V P
  W (dil @^-1` A) Q0 phi0 psi0 geo sys cp sub f cf.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
rewrite aer_flux_unit_patch in src.
exact (real_total_integral_scale integral.1.1 price src).
Qed.
End FluxTiltUnit.
