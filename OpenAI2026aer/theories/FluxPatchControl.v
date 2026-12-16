(** OpenAI (2026), Lemma 6.2. The fraction estimate on the actual chart. *)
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
  GaussianKernel ContactBorelSource.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxPatchControl.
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
Local Notation G := (@aer_flux_return R m y l).
Local Notation tr := (@aer_flux_translate R m y l).
Local Notation placed := (@aer_flux_placed R m y l).
Local Notation mid := (@aer_contact_midpoint R m (16*1)).
Local Notation price := ((l^+m)^-1).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation area B := (psi @` (G @` B)).
Local Notation reg B := (F @^-1` (area B)).
Local Notation here z := (tr (phi (F z))).
Local Notation nu := (measure_pushforward p weight).
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).
Local Notation chi := (@CharacteristicFunction.value R (bundle U)).
Local Notation law := (@CharacteristicFunction.laws R (bundle U)).
Local Notation charge := (fun rho => @aer_contact_total R Y rho
  (coord (proj tilt)) (coord (proj ref))).
Hypotheses (lp : 0 < l) (room : cb y (4* l) `<=` Q).
Local Notation pow := (@real_power R).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation peak := (pow (2* pi) (-(m%:R/2))).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation prof := ((5:R)*2^+m).
Local Notation height := (m%:R*40:R).
Variables (rho : set Y -> \bar R) (x : Y) (s B eps : R).
Local Notation mu := (placed (charge rho)).
Local Notation N0 := (placed (coord nu)).
Local Notation L := (pow B eps).
Local Notation M := (@aer_flux_window R L).
Local Notation ball := (cb x (height*(M* s))).
Local Notation side := (@aer_grid_side R).
Variable cut : bundle U -> R.
Local Notation gauss w := (@aer_gaussian R Y x w m).
Local Notation g t z := (price*(cut z* gauss t (here z))).
Local Notation r z := (mdist x (here z) / s).
Local Notation cost z := (g s z*(1+(r z)^+2)* tilt z).

Local Lemma flux_three : (1:R)+3 <= 4*1.
Proof. by lra. Qed.

(** Source for [aer_flux_patch_control]: blueprint pk:reverse.
    The mass and tilt on the two Borel parts of a cube
    are computed on the original bundle. The moment
    estimate is used on the lifted enlarged ball. *)
Theorem aer_flux_patch_control (p0 K L0 h z : R) (j d : nat)
    (Y0 W0 U0 F0 : bundle U -> R) (u v w g0 v2 : R) :
    0 < s -> mdist mid x <= 1 -> 40*(M* s) < 1 -> height*(M* s) <= 3 ->
    is_measure rho -> @aer_contact_finite_measure R Y mu ->
    (forall z0, 0 <= cut z0 <= 1) ->
    (forall z0, cut z0 != 0 -> patch (F z0)) ->
    16 <= L -> 1 <= log0 L -> 1 <= M -> 2 < p0 -> 0 < z -> z^+2 = exp0 (-h) ->
    (d+10)%:R <= (p0-2)* j%:R ->
    exp0 (-h) <= (L^+(j+j+10+4+2))^-1 ->
    prof* peak*(40* M)^+m <= L -> prof*(L0* pow 2 (K-2)) <= L ->
    (mu ball <= (L* exp0 (-h)* s^+m)%:E)%E ->
    (forall I, I `<=` cb mid (4*1) -> (N0 I <= L%:E * vol I + mu I)%E) ->
    (forall z0, reg ball z0 ->
      0 <= Y0 z0 /\ g s z0* pow (Y0 z0) p0 <= W0 z0) ->
    u <= L^+2* exp0 (-h) -> exp0 (-h)/L <= g0 ->
    v2 <= L0* pow 2 (K-2)* exp0 (-h) -> w <= L^+d* pow z p0 ->
    int U0 u -> int F0 g0 -> int W0 w -> int (fun z0 => cost z0) v ->
    int (fun z0 => g (2* s) z0* tilt z0) v2 ->
    (forall z0, 0 <= W0 z0) ->
    measure_almost_everywhere V [set z0 |
      [ /\ 0 <= U0 z0, U0 z0 <= g s z0*(Y0 z0)^+2 &
        (F0 z0)^+2 <= U0 z0* cost z0 ]] ->
    @aer_grid_reverse R m mu B eps (j+j+10+4+2)%N x (M* s) h.
Proof.
move=> sp near short small mr fm cf present
  size big one p2 zp zz rate tiny high fee mass order moment
  first flux double higher iu iF iw iv iv2 nn pt.
have box : ball `<=` cb mid (4*1).
  move=> b by0; apply: (le_trans (metric_triangle mid x b)).
  apply: (le_trans (lerD near (le_trans by0 small))).
  exact flux_three.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
have pn : 0 < price by rewrite invr_gt0 exprn_gt0.
split=> // t i scale inside into.
pose C0 := @aer_grid_cube R m (aer_grid_shift t) i.
have sub : C0 `<=` cb mid (4*1) := subset_trans into box.
have cmp := le_trans (measure_mono (aer_contact_is_measure fm) into) mass.
apply: (@aer_flux_grid_control R m x s L price (bundle U) (fun z0 => here z0)
  cut tilt sp pn cf (aer_tube_tilt_nonnegative tube) V mu N0 (fun H0 => reg H0)
  integral.1.1 fm (aer_grid_shift t) i p0 K L0 h z j d
  Y0 W0 U0 F0 u v w g0 v2 size big one p2 zp zz rate tiny high fee
  scale inside cmp _ _ _ _ _ first flux double higher iu iF iw iv iv2 nn pt).
- by move=> H0 sub0; exact (order _ (subset_trans sub0 sub)).
- move=> H0 sub0 bor.
  exact (@aer_flux_patch_mass R n m k S U Xi D curved V P W A Q phi psi geo
    chart cq qa y l lp room H0 (subset_trans sub0 sub) bor (L/(side i.1)^+m)).
- move=> H0 sub0 bor.
  exact (@aer_flux_patch_tilt R n m k S U tube Xi D curved V P W A Q phi psi geo
    chart cq qa y l lp room H0 (subset_trans sub0 sub) bor rho mr).
- move=> H0 sub0 z0 nz hz.
  apply: (@aer_flux_patch_point R n m S U W A Q phi psi chart qa y l lp
    room H0 z0 (subset_trans sub0 sub)).2.
  exact (conj (present _ nz) hz).
move=> H0 sub0 z0 [a0 [a1 h1 <-] eqn].
apply: moment; exists (G a1)=> //.
by exists a1=> //; exact (into _ (sub0 _ h1)).
Qed.
End FluxPatchControl.
