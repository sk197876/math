(** OpenAI (2026), Lemma 6.2. Combine the integral estimates on the bundle. *)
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
  FluxPlacement FluxPlacementBalls FluxPlacementOrder ContactWeight ContactCell
  ContactFarChart ContactCombination ExcessProjection RealIntegrals WeightedImage
  FluxPatch FluxMasks FluxPatchMass FluxArea FluxWindow FluxGridControl
  GridScale GridBorel GridForest GridShifts GridDensity GridReverse
  GaussianKernel ContactBorelSource SelectionMeasure ChartPullback ContactFarIntegral FluxTiltBundle FluxTiltUnit FluxPlacement
  GaussianField GaussianCutoff GaussianProbes FluxTiltGaussian FluxChartGaussian ExcessWitness FluxWitnessIntegrals
  FluxWeight FluxMomentBound FluxPatchControl.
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

Section FluxWitnessControl.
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
Variables (rho : set Y -> \bar R) (B eps : R).
Local Notation G := (@aer_flux_return R m y l).
Local Notation placed := (@aer_flux_placed R m y l).
Local Notation mid := (@aer_contact_midpoint R m (16*1)).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation area D1 := (psi @` (G @` D1)).
Local Notation nu := (measure_pushforward p weight).
Local Notation charge := (@aer_contact_total R Y rho
  (coord (proj tilt)) (coord (proj ref))).
Hypothesis room : cb y (4* l) `<=` Q.
Local Notation pow := (@real_power R).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation peak := (pow (2* pi) (-(m%:R/2))).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation prof := ((5:R)*2^+m).
Local Notation height := (m%:R*40:R).
Local Notation mu := (placed charge).
Local Notation N0 := (placed (coord nu)).
Local Notation L := (pow B eps).
Local Notation M := (@aer_flux_window R L).
Local Notation ball := (cb x (height*(M* s))).
Local Notation region := (p @^-1` (area ball)).
Local Notation tilt0 t := (price* val0 (push (coord (proj tilt))) (gg t)).
Local Notation X0 := ((l* s)^+m).

(** Source for [aer_flux_witness_control]: blueprint pk:reverse.
    The witness furnishes the mixed flux and the second
    moment. Use the higher moment only on the part of
    the bundle over the enlarged cube. *)
Theorem aer_flux_witness_control (p0 K L0 h z : R) (j d : nat) :
    0 < s -> mdist mid x <= 1 -> 40*(M* s) < 1 -> height*(M* s) <= 3 ->
    is_measure rho -> @aer_contact_finite_measure R Y mu ->
    continuous f -> (forall b, 0 <= f b <= 1) -> (forall b, ~ Q0 b -> f b = 0) ->
    16 <= L -> 1 <= log0 L -> 1 <= M -> 2 < p0 -> 0 < z -> z^+2 = exp0 (-h) ->
    (d+10)%:R <= (p0-2)* j%:R ->
    exp0 (-h) <= (L^+(j+j+10+4+2))^-1 ->
    prof* peak*(40* M)^+m <= L -> prof*(L0* pow 2 (K-2)) <= L ->
    (mu ball <= (L* exp0 (-h)* s^+m)%:E)%E ->
    (forall I, I `<=` cb mid (4*1) -> (N0 I <= L%:E * vol I + mu I)%E) ->
    @aer_flux_moment_bound R n m U V a g0 L z (6/(l* s)) (fun w => value s w)
      region p0 d ->
    tilt0 (2* s) <= L0* pow 2 (K-2)* exp0 (-h) ->
    witness (L^+2* exp0 (-h)) (exp0 (-h)/L) ->
    @aer_grid_reverse R m mu B eps (j+j+10+4+2)%N x (M* s) h.
Proof.
move=> sp near short small mr fm cont cf off
  size big one p2 zp zz rate tiny high fee mass order moment double hit.
have [Y0 [F0 [u [v [yn [slope [iu [iw [iv [first [flux bound]]]]]]]]]]] :=
  @aer_flux_witness_integrals R n m k S U tube V Q phi psi y l lp x s f a g0
  _ _ sp cf hit.
have total : u <= L^+2* z^+2 by rewrite zz.
have [P0 [w [ip higher pn major]]] := moment Y0 u yn slope iw total.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
have ip0 := @aer_flux_weight_pullback R n m U V (aer_tube_open tube) integral.1 P0 w ip.
have [v0 it] := @aer_flux_tilt_weight R n m k S U tube Xi D curved V P
  W A Q phi psi geo chart cq qa y l lp x s f cont off sp.
have it0 := @aer_flux_tilt_test R n m k S U tube Xi D curved V P
  W A Q phi psi geo chart cq qa y l lp x f cont off (2* s).
have cp := @aer_flux_chart_cutoff R n m S Q phi psi y l lp f cf.
refine (@aer_flux_patch_control R n m k S U tube Xi D curved V P W A Q phi psi
  geo chart cq qa y l lp room rho x s B eps (fun t => cut (pos t))
  p0 K L0 h z j d (fun t => Y0 (g0 (pos t))) (fun t => P0 (pos t))
  (fun t => U0 Y0 (pos t)) F0 u v0 w v (tilt0 (2* s))
  sp near short small mr fm (fun t => (cp (pos t)).1) (fun t => (cp (pos t)).2)
  size big one p2 zp zz rate tiny high fee mass order _ first flux double higher
  iu iv ip0 it it0 (fun t => pn (pos t)) _).
- by move=> t reg; split; [exact (yn _) | exact (major (pos t) reg)].
apply: (measure_almost_everywhere_mono integral.1.1 _
  (measure_almost_everywhere_true integral.1.1))=> t _.
have np := @aer_flux_chart_positive R n m S Q phi psi y l lp x f cf s (pos t) sp.
split; [exact (mulr_ge0 np (sqr_ge0 _)) | exact (lexx _) | exact (bound t)].
Qed.
End FluxWitnessControl.
