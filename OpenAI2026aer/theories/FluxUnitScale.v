(** OpenAI (2026), Lemma 6.2. Gaussian prices on the comparison patch. *)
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
  RealIntegrals WeightedImage GaussianKernel ContactBorelSource SelectionMeasure ChartPullback ContactFarIntegral FluxTiltBundle FluxTiltUnit FluxPlacement
  GaussianField GaussianCutoff GaussianProbes FluxChartGaussian ChargeKernel FluxWindow FluxWindowPeak.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import MeasureDensityUP MeasureDensityNullSets RadonSupport
  RadonCompactScalarIntegral CompactSupportFunctionUP.
From Federer Require Import InnerNormInequalities CoveringFamilyUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxUnitScale.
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
Variables (x : Y) (s : R) (f : Y -> line).
Local Notation shift := (@aer_contact_displacement R m 0 1).
Local Notation centre := (x-shift).
Local Notation tr := (@aer_flux_translate R m y l).
Local Notation g t := (@aer_gaussian R Y x t m).
Local Notation gg t := (aer_local_gaussian centre t f).
Local Notation cut w := (back f (p w)).
Local Notation here w := (tr (phi (p w))).
Local Notation value t w := (price*(cut w* g t (here w))).
Local Notation r t w := (mdist x (here w)/t).
Local Notation dir t w := (aer_gaussian_direction centre t (phi0 (p w))).
Variables (L : R).
Local Notation pow := (@real_power R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation peak := (pow (2* pi) (-(m%:R/2))).
Local Notation X0 := ((l* s)^+m).
Local Notation M := (@aer_flux_window R L).
Local Notation G := (@aer_flux_return R m y l).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation ob := (@metric_open_ball R Y).
Hypotheses (sp : 0 < s) (cf : forall z, 0 <= f z <= 1).

(** Source for [aer_flux_unit_peak]: blueprint eq:pk:moment-dilation.
    Use the physical volume scale in the moment integral.
    It is no greater than the volume of the lifted cube. *)
Lemma aer_flux_unit_peak (w : X) :
    peak <= L -> 0 <= value s w <= L/X0.
Proof.
move=> high.
have pn : 0 < price by rewrite invr_gt0 exprn_gt0.
have pn0 := ltW pn.
have cp := (@aer_flux_chart_cutoff R n m S Q phi psi y l lp f cf w).1.
apply/andP; split.
- exact (@aer_flux_chart_positive R n m S Q phi psi y l lp x f cf s w sp).
have bound := @aer_charge_peak R m x s (here w) sp.
rewrite exprMn invfM [L*(_*_)]mulrCA.
apply: (ler_wpM2l pn0).
apply: (le_trans _ (ler_wpM2r (ltac:(by rewrite invr_ge0 exprn_ge0 // ltW) : 0 <= (s^+m)^-1) high)).
apply: le_trans _ bound.
exact (ler_piMl (ltW (aer_gaussian_positive x m sp _)) (andP cp).2).
Qed.

(** Source for [aer_flux_unit_window]: blueprint eq:pk:moment-dilation.
    The lower Gaussian bound holds on the whole comparison
    patch. No relation between lists at different radii
    is needed in this estimate. *)
Lemma aer_flux_unit_window (v c A0 r0 : R) (j : nat) :
    0 < L -> 1 <= log0 L -> 0 <= A0 -> 40* A0^+2 <= j%:R ->
    r0 <= l*(A0* M* s) -> ob (G x) r0 `<=` Q ->
    0 < c -> c* s^+m <= price* v -> 1 <= L* c* peak ->
    (forall b, ob (G x) r0 b -> f (unit b) = 1) ->
    forall w : X, (psi @` (ob (G x) r0)) (p w) ->
    1 <= L^+j.+1* v* value s w.
Proof.
move=> ln big an large radius inside cp volume cap one w [b hb eqn].
have bp : patch (p w) by exists b=> //; exact (@inside _ hb).
have sub := @inside _ hb.
have hit : (psi0 @` Q0) (p w).
  by rewrite (@aer_flux_unit_patch R n m Q psi y l lp).
have flat : cut w = 1.
  rewrite (aer_chart_lift_on phi0 f hit) -eqn /= (norm_coordinate_cancel chart (@qa _ sub)).
  exact (one _ hb).
rewrite flat mul1r.
have narrow : mdist x (here w) <= A0* M* s.
  rewrite -(ler_pM2l lp) -(@aer_flux_return_distance R m y l lp)
    (aer_flux_translateK y lp) -eqn (norm_coordinate_cancel chart (@qa _ sub)).
  exact (le_trans (ltW hb) radius).
have pn : 0 < price by rewrite invr_gt0 exprn_gt0.
exact (@aer_flux_window_normalise R m x (here w) s L price v c A0 j
  sp ln big an large narrow pn cp volume cap).
Qed.
End FluxUnitScale.
