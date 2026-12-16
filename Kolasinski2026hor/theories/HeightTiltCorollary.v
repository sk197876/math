(** MK2, Corollary 4.8. For a stationary varifold, the weighted
    tilt is controlled by the height over the reference submanifold. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP Bilinear HomInner InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  InnerNormTopologyAdapters InnerNearestUP FiniteCoordinates EuclideanHomOperator HomSpaceTopology
  NormRegularity NormDifferentialUP MeasurableFunctionUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralBounds MeasureNonnegativeLowerIntegral
  PartialAbsolutePartsGraph SummableRealFunctionUP TopologicalBorel TotalScalarLpUP
  TotalScalarLpFiniteSeminorm
  CompactSupportFunctionUP SmoothCompactSet RealPower RealPowerHalfNatural ExtendedPositivePower.
From Federer1959 Require Import ReachDefinition.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalProjectors
  AllardFirstVariation AllardFiniteMeanCurvature.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestClass HeightTube HeightTestClassOne HeightClassOneStationarity HeightMinimalPointwise HeightTiltFieldMeasurability HeightTiltSquareIntegral HeightDistanceWeightIntegral HeightFiniteSquareLp HeightTiltIntegrated.
From MK2 Require Import HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightTiltCorollary.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation NR := (fun x : R^o=>`|x|).
Local Notation hNR := (@scalar_absolute_value_norm R).
Local Notation E := (real_norm_metric_space NX).
Local Notation EM := (inner_metric_space hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation U := (@mk2_height_tube R n m).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation alpha := (@mk2_height_normal_displacement R n).
Local Notation kappa := (@mk2_height_curvature_bound R n m).
Local Notation dist := (@federer1959_distance R n).
Local Notation tilt := (@mk2_height_tilt_field R n m).
Local Notation height := (@mk2_height_distance_field R n).
Local Notation I := (@has_simplified_first_variation_value R n m).
Local Notation Ext := (@mk2_height_extend_differential R n).

Theorem mk2_4_8_height_to_tilt (V : set GB -> \bar R) (M G : set X)
    (phi : X -> R) (Dphi : X -> Hom X R^o) (A : R) :
  (m<=n)%N -> @mk2_4_1_height_setup R n m M -> open (G : set EM) -> G `<=` U M ->
  0<A -> norm_class_all_orders NX hNR G phi ->
  compact (@real_function_support R E phi) -> @real_function_support R E phi `<=` G ->
  (forall x, G x -> `|phi x|<=1) ->
  (forall x, G x -> has_norm_differential N NR G phi x (Dphi x)) ->
  (forall x u, G x -> `|Dphi x u|<=A*N u) ->
  (forall x, G x -> @allard_is_finite_mean_curvature R n m M (npp M x) 0) ->
  (forall x, G x -> (kappa M*dist M x<=(1/2:R)%:E)%E) ->
  is_measure V -> (forall B, borel_set B -> measure_measurable V B) ->
  (forall C : smooth_compact_set NX G, measure_measurable V (pi @^-1` smooth_compact_carrier C) /\
    V (pi @^-1` smooth_compact_carrier C) \is a fin_num) ->
  (forall f Df, @is_first_variation_test_field R n G f Df -> I V (Ext G Df) 0%E) ->
  exists (t : R) (h : \bar R),
    is_measure_integral V (real_total_integrand (fun z=>(tilt M G phi z)^+2)) t%:E /\
    is_measure_integral (varifold_weight V) (real_total_integrand
      (fun x=>(if `[<G x>] then fine (dist M x) else 0)^+2)) h /\
    ((Num.sqrt t)%:E <= (2*(2*A+n%:R*fine (kappa M)))%:E * extended_positive_power h (1/2))%E.
Proof.
move=> hmn hM hG hGU hA hSmooth hSupp hSuppG hPhi hDphi hAb hFlat hHalf hV hB hFinite hStat.
have hGO := (inner_norm_openP hP G).1 hG.
pose g x := phi x^+2*:alpha M x.
have [K [D [hD hOff]]] := @mk2_height_test_class_one R n m M G phi hM hGO hGU hSmooth hSupp hSuppG.
have hSt := @mk2_height_class_one_stationarity R n m V G g D K hV hGO hFinite hStat hD hOff.
pose T := tilt M G phi.
pose Q := height M G.
pose Z (z : GB) := Q z.1.
pose k := fine (kappa M).
have hk0 : 0<=k := fine_ge0 (@mk2_height_curvature_nonnegative R n m M).
have hT := @mk2_height_tilt_field_measurable R n m V M G phi hV hB hM hG hGU (hSmooth 1%N).
have hZ := @mk2_height_distance_bundle_measurable R n m V M G hV hB hM hG hGU.
pose Kphi := @Build_smooth_compact_set R X N NX G (@real_function_support R E phi) hSuppG hSupp.
have [hKS hKF] := hFinite Kphi.
have [t hTi] := @mk2_height_tilt_square_integral R n m V M G phi hV hM hGU hPhi hT hKS hKF.
have [h [hZi hQi]] := @mk2_height_distance_weight_integral R n m V M G hV hZ.
exists t,h; split; first exact: hTi.
split.
- have he : (fun x : EM=>(Q x)^+2) =
      (fun x : EM=>(if `[<G x>] then fine (dist M x) else 0)^+2).
    apply: funext=> x; by rewrite /Q (mk2_height_distance_field_value hGU x).
  by rewrite -he; exact: hQi.
have hQ0 x : 0<=Q x.
  rewrite /Q /mk2_height_distance_field; case: asboolP=> _; [exact: inner_norm_nonnegative|exact: lexx].
have hT0 z : 0<=T z.
  rewrite /T /mk2_height_tilt_field; case: asboolP=> _; last exact: lexx.
  exact: mulr_ge0 (normr_ge0 _) (hom_operator_norm_nonnegative hP hP bP _).
have hh0 : (0<=h)%E.
  rewrite (measure_lower_integral_unique hZi.2.2 (measure_lower_integral_specification V _)).
  apply: (@measure_lower_integral_nonnegative R GB V hV).
  apply: (@measure_almost_everywhere_mono R GB V hV setT _ _ (measure_almost_everywhere_true hV))=> z _.
  exists (Z z^+2)%:E; split; first exact/real_total_integrand_graph.
  by rewrite lee_fin sqr_ge0.
case: h hZi hh0 hQi=> [a hZi ha hQi|hZi _ hQi|hZi //].
- have [hTL hTnorm] := @mk2_height_square_integral_lp R GB V T t hV hT0 hT hTi.
  have [hZL hZnorm] := @mk2_height_square_integral_lp R GB V Z a hV (fun z=>hQ0 z.1) hZ hZi.
  have hK0 := @mk2_height_curvature_nonnegative R n m M.
  have hKfin : kappa M \is a fin_num by rewrite (ge0_fin_numE hK0); exact: hM.2.
  have hKE : kappa M = k%:E := esym (fineK hKfin).
  have hRad x (hx : G x) : k*N (alpha M x)<=1/2.
    have hNear := (federer1959_nearest_point_specification (mk2_height_tube_nearest (hGU x hx))).1.
    have hDist := (@federer1959_distance_nearest R n M x (npp M x) (inner_nearest_member_law hNear)).2 hNear.
    by move: (hHalf x hx); rewrite hKE hDist -EFinM lee_fin.
  have hAll := @mk2_height_minimal_pointwise R n m M G phi Dphi D A hmn hM hGO hGU hA
    hSmooth hSupp hSuppG hPhi hDphi hAb hFlat hRad hD.
  have hInt := @mk2_height_tilt_integrate R GB V hV T Z
    (@simplified_first_variation_integrand R n m (Ext G D)) n m A k hmn (ltW hA) hk0
    hTL hZL hT0 (fun z=>hQ0 z.1) hSt.
  have hPts z : T z^+2<=@simplified_first_variation_integrand R n m (Ext G D) z+
      (2*A+n%:R*k)*(T z*Z z)+(2 * m%:R*k^+2)*Z z^+2.
    rewrite /T /Z /Q /mk2_height_tilt_field /mk2_height_distance_field
      /simplified_first_variation_integrand /mk2_height_extend_differential.
    case: asboolP=> hz.
    + exact: (hAll z.1 hz (set_val z.2) (projection_grassmannP z.2)).
    + by rewrite expr0n // (bil0l (inner_bilinear (hom_inner_productP hP hP bP))) !mulr0 ?mul0r ?addr0 ?add0r lexx.
  have hBound := hInt hPts.
  rewrite hTnorm hZnorm in hBound.
  rewrite /extended_positive_power.
  have hRoot : real_power a (1/2)=Num.sqrt a.
    move: ha; rewrite lee_fin=> hA0.
    case: (eqVneq a 0)=> [->|hNe].
    + by rewrite real_power_zero_base ?divf_neq0 ?oner_neq0 ?pnatr_eq0 // sqrtr0.
    + apply: real_power_positive_square_root.
      by rewrite lt_neqAle eq_sym hNe hA0.
  by rewrite hRoot -EFinM lee_fin.
- have hConst : 0 < 2*(2*A+n%:R*k).
    have hn0 := mulr_ge0 (ler0n R n) hk0.
    nra.
  by rewrite /extended_positive_power (gt0_muley (lte_tofin hConst)) leey.
Qed.
End HeightTiltCorollary.
