(** Federer (1969), 5.2.3, pp. 534–535: Gårding's
    inequality on the original open domain, with the
    exact printed oscillation and lower-order coefficients. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormRegularity NormClassZeroTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts InnerProductUP
  InnerNorm InnerMetric FiniteNormEquivalence HilbertFormCompactness
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions EuclideanBallVolume
  CoveringFamilyUP MetricSetSeparationInfimum ExtendedRealBounds
  CompactSupportFunctionUP SmoothingKernelUP SymmetricForms SymmetricOperatorNorm
  RealMetricBackground BorelFunctionUP BorelFunctionBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureDensityNullSets RealSubsetIntegralGraph SummableRealFunctionUP
  CurrentMapDifferential EllipticSystemForms EllipticTestExtension EllipticTestLocalization
  EllipticTestGradient EllipticCoefficientContinuity EllipticGardingCoefficientExtension
  EllipticKernelMass EllipticKernelProductContinuous EllipticFrozenProductMeasurable
  EllipticGardingAssembly.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GardingInequality.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun q : R^o => `|q|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation HT := (inner_metric_space hH).
Local Notation NHT := (real_norm_metric_space GH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation alpha := (euclidean_unit_ball_volume R m).
Local Notation int := (fun (g : T -> R) (z : R) =>
  is_measure_integral mu (real_total_integrand g) z%:E).
Variable U : set X.
Variables (theta : X -> Y) (psi : X -> R^o).
Local Notation K := (@real_function_support R NT (fun x => NY (theta x))).
Local Notation Kp := (@real_function_support R NT psi).
Local Notation D := (@current_map_differential R m k U theta).
Local Notation D0 := (@current_map_differential R m k setT theta).
Local Notation t2 := (fun x : T => NY (theta x) ^+ 2).
Variable A : X -> S_m H R^o 2.
Variables c M C d eps : R.
Local Notation P := (C ^+ 4 * alpha / d).
Local Notation ball := (fun b : T => metric_open_ball b eps).

(** Source for [elliptic_garding_inequality]: the first
    displayed implication on p. 535 of Federer 5.2.3.
    The margin uses the distance from the actual support
    to the complement of U. The product-measurability premises are proved
    from the original coefficient continuity. *)
Theorem elliptic_garding_inequality (u s w : R) :
  is_elliptic_system_test U theta -> @open NT U ->
  norm_class_all_orders GX GR setT psi ->
  @compact NT Kp -> Kp `<=` [set x | NX x < 1] ->
  is_smoothing_kernel (fun x => psi x ^+ 2) ->
  0 < C -> 0 <= M -> 0 < d -> d < C ^+ 2 * alpha -> 0 < eps ->
  (forall x, `|psi x| <= C) ->
  (forall x y, `|psi x-psi y| <= C * NX (x-y)) ->
  is_elliptic_coefficient_continuous NX GH U A ->
  (forall b, U b -> is_strong_ellipticity_bound (A b) c) ->
  (forall b, U b -> (symmetric_operator_norm GH.1 NR (A b) <= M%:E)%E) ->
  (eps%:E < @metric_set_distance_infimum R T K (~` U))%E ->
  (forall b x, K x -> ball b x ->
    (symmetric_operator_norm GH.1 NR (A b - A x)%R <= d%:E)%E) ->
  is_measure_subset_integral mu U (real_total_integrand t2) u%:E ->
  is_elliptic_gradient_square U D s -> is_elliptic_energy U A D D w ->
  w + (c+M) * 2 * alpha * P * eps^-1 ^+ 2 * u >=
    (c - (c+M+1)*d) * s.
Proof.
move=> hTest hU hPsi hKp hKp1 hKernel hC hM hd hdC he hAmp hLip hA hStrong hBound
  hDist hOsc hu hs hw.
have hMargin (b x : T) : K x -> ball b x -> U b.
  move=> hx hb; case: (pselect (U b))=> // hu0.
  have hCross : @metric_set_cross_distances R T K (~` U) (mdist x b)%:E.
    by exists x; split=> //; exists b.
  have hLower := @extended_real_inf_lower R (@metric_set_cross_distances R T K (~` U))
    (mdist x b)%:E hCross.
  have hGap := lt_le_trans hDist hLower.
  rewrite lte_fin (metric_sym x b) in hGap.
  by move: hGap; rewrite ltNge (ltW hb).
have [hcK [hKU hT0]] := @elliptic_test_actual_support R m k theta U hTest.
have [hD hD0] := elliptic_test_restricted_gradient hTest.
have hWhole := elliptic_test_whole_extension hTest.
have hCT : continuous (fun x : T => (D0 x : HT)).
  have hClass := elliptic_gradient_hilbert_continuous (hWhole.1 1%N).
  have hC0 : continuous (fun x : NT => (D0 x : NHT)).
    move=> x; exact: (@norm_class_zero_continuous_at R X H NX NH GX GH
      setT D0 x hClass Logic.I).
  have hI : continuous (fun x : NHT => (x : HT)).
    move=> x V hV; exact: (inner_real_norm_same_nbhs hH x V).1 hV.
  move=> x; exact: continuous_comp (@euclidean_distribution_inner_to_norm R m x)
    (continuous_comp (hC0 x) (hI (D0 x))).
have hPu : int t2 u.
  apply: (@real_subset_integral_total R T mu U t2 t2 u%:E _ _).1 hu.
  - by move=> x hx.
  - move=> x hx.
    have h := hT0 x (fun h => hx (@hKU x h)).
    by rewrite h inner_norm0 expr0n.
have hPs : int (fun x => NH (D0 x) ^+ 2) s.
  apply: (@real_subset_integral_total R T mu U _ _ s%:E _ _).1 hs.
  - by move=> x hx; rewrite (hD x hx).
  - by move=> x hx; rewrite (hD0 x hx) inner_norm0 expr0n.
case: (pselect (exists b, U b))=> [[b0 hb0]|hEmpty]; last first.
  have hN (x : X) : ~ U x by move=> hx; apply: hEmpty; exists x.
  have hZero : int (fun _ => 0) 0.
    apply: (@measure_integral_graph_equivalent R T mu _ _ 0 _ (measure_extended_zero_integral hm)).
    move=> x y; symmetry; exact: real_total_integrand_graph.
  have hU0 : t2 = (fun _ => 0).
    apply: funext=> x.
    by rewrite (hT0 x (fun h => hN x (@hKU x h))) inner_norm0 expr0n.
  have hS0 : (fun x : T => NH (D0 x) ^+ 2) = (fun _ => 0).
    by apply: funext=> x; rewrite (hD0 x (hN x)) inner_norm0 expr0n.
  have hW0 : int (fun _ => 0) w.
    apply: (@real_subset_integral_total R T mu U _ _ w%:E _ _).1 hw.
    + move=> x hx; exact: False_rect _ (hN x hx).
    + by move=> x hx.
  rewrite hU0 in hPu; rewrite hS0 in hPs.
  have -> := EFin_inj (measure_integral_unique hPu hZero).
  have -> := EFin_inj (measure_integral_unique hPs hZero).
  have -> := EFin_inj (measure_integral_unique hW0 hZero).
  by rewrite !mulr0 addr0.
pose A0 := A b0.
pose C0 := @elliptic_coefficient_extension R X H U A A0.
have hC0 x (hx : U x) : C0 x = A x := @elliptic_coefficient_extension_on R X H U A A0 x hx.
have hC0off x (hx : ~ U x) : C0 x = A0 := @elliptic_coefficient_extension_off R X H U A A0 x hx.
have hSt x : is_strong_ellipticity_bound (C0 x) c.
  case: (pselect (U x))=> hx.
  - rewrite (hC0 x hx); exact: hStrong.
  - rewrite (hC0off x hx); exact: hStrong b0 hb0.
have hCB x : (symmetric_operator_norm GH.1 NR (C0 x) <= M%:E)%E.
  case: (pselect (U x))=> hx.
  - rewrite (hC0 x hx); exact: hBound.
  - rewrite (hC0off x hx); exact: hBound b0 hb0.
have hCO b x : K x -> ball b x ->
    (symmetric_operator_norm GH.1 NR (C0 b - C0 x)%R <= d%:E)%E.
  move=> hx hb.
  by rewrite (hC0 x (@hKU x hx)) (hC0 b (hMargin b x hx hb)); exact: hOsc.
have hPw : int (fun x => elliptic_form_value (C0 x) (D0 x) (D0 x)) w.
  apply: (@real_subset_integral_total R T mu U _ _ w%:E _ _).1 hw.
  - by move=> x hx; rewrite (hC0 x hx) (hD x hx).
  - by move=> x hx; rewrite (hD0 x hx) (bil0l (elliptic_form_symmetric_bilinear _).1).
pose Phi (b x : X) := elliptic_kernel_cutoff psi eps (x-b).
have hBorel := @elliptic_coefficient_extension_evaluation_borel R X H NX GX NH GH U A A0 M hU hM hBound hA.
have hAB (v z : H) : is_borel_function (fun x : T => (elliptic_form_value (C0 x) v z : real_line_metric R)).
  exact: borel_function_composition
    (continuous_borel_function (@euclidean_distribution_inner_to_norm R m)) (hBorel v z).
have hPhi := continuous_borel_function (@elliptic_kernel_joint_continuous R m psi eps hPsi).
have hFr := @elliptic_frozen_product_countably_measurable R m k C0 D0 Phi hCT hPhi hAB.
have hWe := @elliptic_weighted_gradient_countably_measurable R m k D0 Phi hCT hPhi.
exact: (@elliptic_garding_inequality_from_kernel R m k theta psi C0 c M C d eps u s w
  hWhole hPsi hKp hKp1 hKernel hC hM hd hdC he hAmp hLip hSt hCB hCO hPu hPs hPw hFr hWe).
Qed.
End GardingInequality.
