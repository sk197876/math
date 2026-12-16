(** OpenAI (2026), Lemma 6.2. The mass and tilt over a part of a cube. *)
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
  SelectionChart CompactCoordinates CoordinateGradient ContactFarBundle.
From Federer Require Import MeasureRestriction RadonCompactCoverCountablyMeasurable
  CountablyMeasurableUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureScaleIntegral StieltjesDistributionFunction SummableRealArithmetic
  BorelFamilyBasic RadonBorelRegularity.
From OpenAI2026aer Require Import BaseDilation SeparationDilation ContactPlacement
  FluxPlacement FluxPlacementBalls FluxPlacementOrder ContactWeight ContactCell
  ContactFarChart ContactCombination ExcessProjection RealIntegrals WeightedImage FluxPatch FluxMasks.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxPatchMass.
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
Variables (B : set Y).
Hypotheses (sub : B `<=` cb mid (4*1)) (bb : borel_set B).
Local Notation coordB := (G @` B).
Let inc := @aer_flux_patch R m Q y l lp room B sub.
Let borel := @aer_flux_patch_borel R n m k S U Xi D curved V P W A Q phi psi
  geo chart cq qa y l lp room B sub bb.

(** Source for [aer_flux_patch_mass]: blueprint eq:pk:bad-volume
    and eq:pk:bad-mass. The inverse image here is
    measured with respect to the original varifold. *)
Lemma aer_flux_patch_mass (L : R) :
    exists w, placed (coord nu) B = w%:E /\
      int (fun z => L*(price* chi (reg B) z)) (L* w).
Proof.
have [_ [_ [_ [_ [_ [integral [_ [proper _]]]]]]]] := geo.
have ps : patch `<=` S.
  by move=> _ [x qx <-]; exact (norm_coordinate_backward_membership chart (@qa _ qx)).1.
have pb : area B `<=` patch.
  by move=> _ [x bx <-]; exists x=> //; exact (@inc _ bx).
have small : (V (reg B) < +oo)%E :=
  @aer_projected_mass_finite R n m U V integral.1 p S _ patch proper
    (aer_chart_compact_image chart cq qa) ps pb.
have mv := integral.1.1.
have fn : V (reg B) \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative mv _)).
have cut := @aer_characteristic_integral R (bundle U) V mv (reg B)
  (borel_regular_borel_measurable mv (radon_borel_regular mv integral.1.2) borel).
rewrite -(fineK fn) in cut.
exists (price* fine (V (reg B))); split.
- by rewrite (@aer_flux_placed_value R m y l lp _ B sub)
    (aer_compact_coordinate_mass chart qa) (setIidr inc) EFinM (fineK fn).
exact (real_total_integral_scale mv L (real_total_integral_scale mv price cut)).
Qed.

(** Source for [aer_flux_patch_tilt]: blueprint eq:pk:flux-upper.
    The integral over the remaining part of the cube
    is at most the energy of that part. The other
    contributions to the energy are nonnegative. *)
Theorem aer_flux_patch_tilt (rho : set Y -> \bar R) :
    is_measure rho ->
    exists v, (v%:E <= placed (charge rho) B)%E /\
      int (fun z => price*(chi (reg B) z* tilt z)) v.
Proof.
move=> mr.
have [_ [_ [_ [_ [_ [integral _]]]]]] := geo.
have [[mt [_ finite]] [[mc _] _]] :=
  @aer_contact_chart_energy_laws R n m k S U tube Xi D curved V P W A Q phi psi
    geo chart cq qa setT (open_borel_set openT).
have cap := le_lt_trans (measure_mono mt (subsetT coordB)) finite.
rewrite (aer_compact_coordinate_mass chart qa) (setIidr inc) in cap.
have pp : 0 < price by rewrite invr_gt0 exprn_gt0.
have [v [id test _]] := @aer_flux_mask_scaled R (bundle U) V integral.1.1 integral.1.2
  tilt (aer_tube_tilt_nonnegative tube) (@aer_tube_tilt_continuous R n m S U k tube)
  (reg B) price borel pp cap.
exists v; split=> //.
rewrite (@aer_flux_placed_value R m y l lp _ B sub) -id.
have nn : (0 <= price%:E)%E by rewrite lee_fin (ltW pp).
apply: (lee_wpmul2l nn).
have h1 : (coord (proj tilt) coordB <= rho coordB + coord (proj tilt) coordB)%E
  by exact: leeDr (measure_nonnegative mr coordB).
have h2 : (rho coordB + coord (proj tilt) coordB <= charge rho coordB)%E
  by exact: leeDl (measure_nonnegative mc coordB).
apply: le_trans _ (le_trans h1 h2).
by rewrite (aer_compact_coordinate_mass chart qa) (setIidr inc).
Qed.
End FluxPatchMass.
