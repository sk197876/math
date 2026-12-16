(** OpenAI (2026), Lemma 6.2. The mixed test on the original bundle. *)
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
  GaussianField GaussianCutoff GaussianProbes FluxChartGaussian ExcessWitness.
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

Section FluxWitnessIntegrals.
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
Variables (a : nat) (g0 : E -> R_n R a).
Local Notation Z := (R_n R a).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R a)).
Local Notation cost z := (value s (pos z)*(1+(r s (pos z))^+2)* tilt z).
Local Notation U0 := (fun (M : Z -> R) (w : X) => value s w*(M (g0 w))^+2).
Local Notation witness := (@aer_excess_flux_witness R m n S U Q0 phi0 psi0 k
  tube V a l centre s price f g0).

(** Source for [aer_flux_witness_integrals]: blueprint eq:pk:flux-lower
    and eq:pk:flux-weight. The term 1 in the tilt weight also
    accounts for the points where the radial direction vanishes. *)
Theorem aer_flux_witness_integrals (Amax Fmin : R) :
    0 < s -> (forall z, 0 <= f z <= 1) -> witness Amax Fmin ->
    exists (M : Z -> R) (F1 : bundle U -> R) (u v : R),
      (forall z, 0 <= M z) /\
      (forall z w, M z <= M w+6/(l* s)* NZ (z-w)) /\
      int (fun z => U0 M (pos z)) u /\
      is_measure_integral weight (real_total_integrand (fun w => U0 M w)) u%:E /\
      int F1 v /\ u <= Amax /\ Fmin <= v /\
      forall z, (F1 z)^+2 <= U0 M (pos z)* cost z.
Proof.
move=> sp cf [M [D0 [u [v [mn [lip [iu [iw [iv [/andP[un upper] [lower bound]]]]]]]]]]].
have test := @aer_flux_chart_test R n m S Q phi psi y l x f s.
have unit0 : (fun w => price* back (gg s) (p w)*(M (g0 w))^+2) =
    (fun w => U0 M w).
  by apply: funext=> w; rewrite test.
have pos0 w := @aer_flux_chart_positive R n m S Q phi psi y l lp x f cf s w sp.
exists M,D0,u,v; split=> //; split.
- move=> z w; rewrite addrC -lerBlDr.
  exact (le_trans (ler_norm _) (lip z w)).
split.
- have eqn : (fun z => price* back (gg s) (F z)*(M (g0 (pos z)))^+2) =
      (fun z => U0 M (pos z)).
    by apply: funext=> z; rewrite -[value s (pos z)]test.
  by rewrite eqn in iu.
split; first by rewrite unit0 in iw.
split=> //; split=> //; split=> // z.
have step := bound z.
have eqn := @aer_flux_chart_direction R n m S phi y l x s (pos z) sp.
rewrite (test (pos z)) eqn in step.
apply: (le_trans step).
apply: (ler_wpM2l (mulr_ge0 (pos0 _) (sqr_ge0 _))).
rewrite mulrA; apply: (ler_wpM2r (aer_tube_tilt_nonnegative tube z)).
apply: (ler_wpM2l (pos0 _)).
by rewrite lerDr ler01.
Qed.
End FluxWitnessIntegrals.
