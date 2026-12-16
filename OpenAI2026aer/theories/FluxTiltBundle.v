(** OpenAI (2026), Lemma 6.2. Tilt in a coordinate patch. *)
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
  RealIntegrals WeightedImage GaussianKernel ContactBorelSource SelectionMeasure ChartPullback ContactFarIntegral.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import MeasureDensityUP MeasureDensityNullSets RadonSupport
  RadonCompactScalarIntegral CompactSupportFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxTiltBundle.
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
Local Notation pull := (aer_chart_lift phi psi Q).

(** Source for [aer_flux_tilt_bundle]: blueprint eq:pk:flux-weight.
    In the change of variables, integrate with respect to the
    projected tilt before multiplying by the inverse volume. *)
Theorem aer_flux_tilt_bundle (f : Y -> line) :
    continuous f ->
    is_measure_integral V (real_total_integrand
      (fun z => pull f (F z) * tilt z)) (radon_value (coord (proj tilt)) f)%:E.
Proof.
move=> cf.
have [_ [_ [_ [_ [_ [integral [_ [proper smooth]]]]]]]] := geo.
pose B0 := (carrier `&` (p @^-1` patch))%classic.
have ps : patch `<=` S.
  by move=> _ [x qx <-]; exact (norm_coordinate_backward_membership chart (@qa _ qx)).1.
have bu : B0 `<=` U by move=> x [[ux _] _].
have pre := @allard_local_compact_preimage R n m U B0
  (proper patch (aer_chart_compact_image chart cq qa) ps) bu.
have keep z (sz : measure_support V z) (hit : patch (F z)) : B0 (pos z).
  exact (conj (@aer_bundle_support R n m U V integral.1 z sz) hit).
have iv := @aer_contact_far_test R m n S W A Q phi psi chart cq qa
  (bundle U) V integral.1.1 integral.1.2 F (aer_projected_continuous smooth)
  tilt (aer_tube_tilt_nonnegative tube) (@aer_tube_tilt_continuous R n m S U k tube)
  setT (open_borel_set openT) (pos @^-1` B0) f pre keep cf.
have eqn : (fun z => pull f (F z) * @CharacteristicFunction.value R
    (bundle U) setT z * tilt z) = (fun z => pull f (F z) * tilt z).
  apply: funext=> z.
  by rewrite (characteristic_on_set (@CharacteristicFunction.laws R
    (bundle U) setT) (I : setT z)) mulr1.
have full (J0 : set (bundle U) -> \bar R) : measure_restrict J0 setT = J0.
  by apply: funext=> H0; rewrite /measure_restrict setTI.
by rewrite eqn full in iv.
Qed.
End FluxTiltBundle.
