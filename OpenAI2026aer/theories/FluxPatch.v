(** OpenAI (2026), Lemma 6.2. The patch over a subset of a cube. *)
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
  ContactFarChart ContactCombination ExcessProjection RealIntegrals WeightedImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxPatch.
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

(** Source for [aer_flux_patch]: blueprint eq:pk:bad-mass.
    Both changes of coordinates are injective on the
    part of the chart over the cube. *)
Lemma aer_flux_patch (B : set Y) : B `<=` cb mid (4*1) ->
    G @` B `<=` Q.
Proof.
move=> sub.
exact (subset_trans (@aer_flux_placed_subset R m y l lp B sub) room).
Qed.

(** Source for [aer_flux_patch_borel]: blueprint eq:pk:bad-mass.
    The excluded region can meet the boundary of the
    chosen cube. Its inverse image is Borel. *)
Lemma aer_flux_patch_borel (B : set Y) :
    B `<=` cb mid (4*1) -> borel_set B -> borel_set (reg B).
Proof.
move=> sub bb.
have [_ [_ [_ [_ [_ [_ [_ [_ smooth]]]]]]]] := geo.
have cf : continuous F := aer_projected_continuous smooth.
apply: (borel_function_preimage (continuous_borel_function cf)).
have eqn : G @` B = tr @^-1` B.
  apply/seteqP; split.
  - by move=> _ [z bz <-]; rewrite /preimage /= (aer_flux_returnK y lp).
  by move=> z hz; exists (tr z)=> //; exact (aer_flux_translateK y lp z).
have ct : continuous tr.
  have inv := @aer_separation_inverse_continuous R m y l lp.
  have sh := @aer_contact_shift_continuous R m (@aer_contact_displacement R m 0 1).
  by move=> z; exact (@continuous_comp Y Y Y _ _ z (inv z) (sh _)).
have bor : borel_set (G @` B).
  by rewrite eqn; exact (borel_function_preimage (continuous_borel_function ct) bb).
have h := @aer_excess_image R m n S W A phi psi chart Q cq qa _ bor.
by rewrite (setIidr (aer_flux_patch sub)) in h.
Qed.

(** Source for [aer_flux_patch_point]: blueprint eq:pk:bad-mass.
    Restrict the pointwise test to the lifted patch. *)
Lemma aer_flux_patch_point (B : set Y) (z : bundle U) :
    B `<=` cb mid (4*1) ->
    reg B z <-> patch (F z) /\ B (here z).
Proof.
move=> sub; have bound := aer_flux_patch sub.
split.
- move=> [b hb eqn]; split.
  + by exists b=> //; exact (bound _ hb).
  rewrite -eqn (norm_coordinate_cancel chart (@qa _ (bound _ hb))).
  by move: hb=> [v bv <-]; rewrite (aer_flux_returnK y lp).
move=> [[b qb eqn] hit].
exists b=> //; rewrite -eqn (norm_coordinate_cancel chart (@qa _ qb)) in hit.
by exists (tr b)=> //; exact (aer_flux_translateK y lp b).
Qed.
End FluxPatch.
