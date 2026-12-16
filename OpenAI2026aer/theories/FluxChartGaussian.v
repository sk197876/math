(** OpenAI (2026), Lemma 6.2. The Gaussian at the translated centre. *)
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
  GaussianField GaussianCutoff GaussianProbes.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import MeasureDensityUP MeasureDensityNullSets RadonSupport
  RadonCompactScalarIntegral CompactSupportFunctionUP.
From Federer Require Import InnerNormInequalities.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxChartGaussian.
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

(** Source for [aer_flux_chart_distance]: blueprint eq:pk:cube-range.
    Translation preserves the distance to the centre. *)
Lemma aer_flux_chart_distance w :
    mdist centre (phi0 (p w)) = mdist x (here w).
Proof.
have eqn (a b c : Y) : mdist (a-b) c = mdist a (c+b).
  rewrite !inner_metric_distanceE.
  by rewrite opprD addrA addrAC.
exact (eqn x shift (phi0 (p w))).
Qed.

(** Source for [aer_flux_chart_direction]: blueprint eq:pk:flux-weight. *)
Lemma aer_flux_chart_direction w :
    0 < s -> NT (dir s w) = r s w.
Proof.
by move=> sp; rewrite (aer_gaussian_direction_norm _ _ sp) aer_flux_chart_distance.
Qed.

(** Source for [aer_flux_chart_test]: blueprint eq:pk:flux-weight.
    The same factor multiplies the moment and the tilt. *)
Lemma aer_flux_chart_test t w :
    price* back (gg t) (p w) = value t w.
Proof.
by rewrite /aer_chart_lift /aer_local_gaussian /aer_gaussian
  aer_flux_chart_distance mulrA.
Qed.

Hypothesis cf : forall u, 0 <= f u <= 1.

(** Source for [aer_flux_chart_cutoff]: blueprint eq:pk:flux-weight. *)
Lemma aer_flux_chart_cutoff w :
    0 <= cut w <= 1 /\ (cut w != 0 -> patch (p w)).
Proof.
have eqn := @aer_flux_unit_patch R n m Q psi y l lp.
case: (pselect ((psi0 @` Q0) (p w)))=> hit.
- by rewrite (aer_chart_lift_on phi0 f hit) -eqn; split=> //; exact (cf _).
by rewrite (aer_chart_lift_off phi0 f hit) lexx ler01 eqxx.
Qed.

(** Source for [aer_flux_chart_positive]: blueprint eq:pk:flux-weight. *)
Lemma aer_flux_chart_positive t w : 0 < t -> 0 <= value t w.
Proof.
move=> tp.
have ap : 0 < price by rewrite invr_gt0 exprn_gt0.
exact (mulr_ge0 (ltW ap) (mulr_ge0 (andP (aer_flux_chart_cutoff w).1).1
  (ltW (aer_gaussian_positive x m tp _)))).
Qed.
End FluxChartGaussian.
