(** MK2, Remark 4.9. The half-reach condition bounds the cylinder
    radius. Apply Corollary 4.8 with arbitrarily sharp cutoffs
    and enlarge the height integral to the outer closed cylinder. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric HilbertFormCompactness
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP MeasureUP MeasureBasic
  MeasureIntegralUP SummableRealFunctionUP SmoothCompactSet
  ExtendedPositivePower RealPower RealPowerHalfNatural.
From Federer1959 Require Import ReachDefinition NearestPointContinuity PositiveReachClosed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardFiniteMeanCurvature.
From MK2 Require Import HeightTube HeightCurvatureBound HeightTiltCorollary HeightTiltFieldMeasurability.
From MK2 Require Import HeightCylinderGeometry HeightCylinderRadiusControl HeightReachCurvatureBound HeightHalfReachTube HeightCylinderCutoff HeightStationaryRestriction HeightCylinderIntegrals HeightCylinderCoefficient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightCylindricalTilt.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation X := (R_n R n).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation G := (projection_grassmann R n m).
Local Notation C := (@mk2_closed_cylinder R n m).
Local Notation reach := (@federer1959_reach R n).
Local Notation D := (@federer1959_distance R n).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation K := (@mk2_height_curvature_bound R n m).
Local Notation rad := (@mk2_height_curvature_radius R n m).
Local Notation U := (@mk2_height_tube R n m).
Local Notation tilt := (@mk2_height_tilt_field R n m).
Local Notation root a := (extended_positive_power a (1/2)).

Theorem mk2_4_9_cylindrical_tilt_height (V : set GB -> \bar R) (M W : set E)
    (q : G) (a : E) (r : R) :
  (0<m<n)%N -> 0<r -> M !=set0 -> @mk2_4_1_height_setup R n m M ->
  open W -> C q a (2*r) (2*r) `<=` W ->
  is_varifold V -> is_stationary_in V W ->
  let G0 := interior (C q a (2*r) (2*r)) in
  (forall x, G0 x -> (D M x<=(1/2:R)%:E*reach M)%E) ->
  (forall x, G0 x -> @allard_is_finite_mean_curvature R n m M (npp M x) 0) ->
  [ /\ ((4*r)%:E<=reach M)%E,
    (reach M<=rad M)%E &
    exists t h : \bar R,
      is_measure_integral V (real_total_integrand (mk2_tilt_on_closed M (C q a r r))) t /\
      is_measure_integral (varifold_weight V)
        (real_total_integrand (mk2_height_on_closed M (C q a (2*r) (2*r)))) h /\
      (root t<=((4+n%:R)/r)%:E*root h)%E ].
Proof.
move=> /andP [hm hmn] hr hNE hM hW hCW hV hStat G0 hHalf hFlat.
have [hR hRadius] := @mk2_height_cylinder_radius_control R n m M q a r hmn hM hr hHalf.
have hMC := @federer1959_4_2_positive_reach_closed R n M hR.
have hRK := mk2_height_reach_le_curvature_radius hMC hM.
split=> //.
have hRa := le_trans hRadius hRK.
have hOG : open G0 := open_interior _.
have hGO : G0 `<=` C q a (2*r) (2*r) := @interior_subset E (C q a (2*r) (2*r)).
have hGW := subset_trans hGO hCW.
have hCG := @mk2_cylinder_inner_to_outer R n m q a r hr.
have hGU x (hx : G0 x) : U M x :=
  (@mk2_height_half_reach_controls R n m M x hMC hNE hM hR hRK (hHalf x hx)).1.
have hK2 x (hx : G0 x) : (K M*D M x<=(1/2:R)%:E)%E :=
  (@mk2_height_half_reach_controls R n m M x hMC hNE hM hR hRK (hHalf x hx)).2.
have hVar := varifold_measure hV.
have hVR := varifold_radon hV.
have hB := borel_regular_borel_measurable hVar (radon_borel_regular hVar hVR).
have hFinite (L : smooth_compact_set NX G0) :
    measure_measurable V (pi @^-1` smooth_compact_carrier L) /\
    V (pi @^-1` smooth_compact_carrier L) \is a fin_num.
  have hP0 : compact (pi @^-1` smooth_compact_carrier L).
    exact (@grassmann_bundle_point_proper R n m (smooth_compact_carrier L) (smooth_compact_is_compact L)).
  split.
  - exact (@radon_compact_measurable R GB V hVar hVR _ hP0).
  - rewrite ge0_fin_numE; first exact (@radon_compact_finite R GB V hVR _ hP0).
    exact: measure_nonnegative.
have hLoc := mk2_height_stationarity_restrict hV hW hGW hStat.
have hC1 := compact_closed (@metric_hausdorff R E) (@mk2_closed_cylinder_compact R n m q a r r).
have hC2 := compact_closed (@metric_hausdorff R E) (@mk2_closed_cylinder_compact R n m q a (2*r) (2*r)).
have hWM := (allard_3_1 hV).1.
have hCut eps (he : 0<eps) := @mk2_height_cylinder_cutoff R n m q a r eps hr he.
have [f0 [D0 [hS0 _ _ [hPhi0 [hOne0 _]]]]] := hCut 1 ltr01.
have hFM0 := @mk2_height_tilt_field_measurable R n m V M G0 f0 hVar hB hM hOG hGU (hS0 1%N).
have [t [ht0 ht]] := mk2_tilt_closed_integral hV hC1 hCG hOne0 hFM0.
have [h [hh0 hh]] := mk2_height_closed_integral hV hMC hNE hC2.
exists t,h; split=> //; split=> //.
have hc : 0<(4+n%:R:R).
  have h4 : 0<(4:R) := ltr0n R 4.
  have hn := ler0n R n.
  lra.
apply: (@mk2_height_cylinder_take_limit R (root t) (root h) (4+n%:R) r
  hc hr _ (extended_positive_power_nonnegative _ _))=> eps he.
have [f [Df [hS hSupp hSuppG [hPhi [hOne hDF]]]]] := hCut eps he.
pose A := r^-1+eps.
have hRi : 0<r^-1 by rewrite invr_gt0.
have hA : 0<A := addr_gt0 hRi he.
have hAbs x (_ : G0 x) : `|f x|<=1.
  by have /andP [hx0 hx1] := hPhi x; rewrite ger0_norm.
have [s [u [hs [hu hSU]]]] := @mk2_4_8_height_to_tilt R n m V M G0 f Df A
  (ltnW hmn) hM hOG hGU hA hS hSupp hSuppG hAbs
  (fun x hx=>(hDF x hx).1) (fun x v hx=>(hDF x hx).2 v) hFlat hK2 hVar hB hFinite hLoc.
have htS := mk2_tilt_closed_le_cutoff hVar hCG hOne ht hs.
have hs0 : 0<=s by move: (le_trans ht0 htS); rewrite lee_fin.
have /andP [hu0 huH] := mk2_height_open_le_closed hWM hGO hu hh.
have hHalfP : 0<(1/2:R) by rewrite divr_gt0 ?ltr0n.
have hL := extended_positive_power_monotone ht0 htS hHalfP.
rewrite (mk2_height_root_fin hs0) in hL.
apply: le_trans hL (le_trans hSU _).
have hA' : r^-1<=A by rewrite /A lerDl; exact: ltW he.
have hCoef := @mk2_height_cylindrical_coefficient R n m M r A hM hr hRa hA'.
have hk0 := fine_ge0 (@mk2_height_curvature_nonnegative R n m M).
have h2A := mulr_ge0 (ler0n R 2) (ltW hA).
have hN := mulr_ge0 (ler0n R n) hk0.
have hCF0 := mulr_ge0 (ler0n R 2) (addr_ge0 h2A hN).
apply: lee_pmul; first by rewrite lee_fin; exact: hCF0.
- exact: extended_positive_power_nonnegative.
- by rewrite lee_fin.
- exact: extended_positive_power_monotone hu0 huH hHalfP.
Qed.
End HeightCylindricalTilt.
