(** Federer (1969), 5.2.6, p. 541. Test the regularized
    equation with the gradient multiplied by a compact
    cutoff. Squaring the resulting inequality gives the
    original bound on every smaller ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals
  constructive_ereal topology lra ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanCoordinateMetric FieldCoordinateFunctional EuclideanHomInnerCharts
  EuclideanDistributionMeasureContext EuclideanLebesgueDimensions EuclideanNormClosedBalls
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormRegularity NormRegularityOperations NormRegularityLinearMaps
  NormRegularityBilinear SmoothTestSpaces SmoothTestRepresentation SmoothCompactSet
  CompactSupportFunctionUP Distributions CurrentMapDifferential CoveringFamilyUP MetricClosedBalls
  MeasureRestriction MeasureSubsetIntegral RealSubsetIntegralAgreement RestrictedIntegralIdentity
  SummableRealFunctionUP BorelRegularMeasureUP PartialFunctionBasic ExtendedPositivePower
  RealPowerNaturalHausdorff EllipticL2 EllipticL2SquaredIntegral
  EllipticCompactL2Norm EllipticLocalMeasurability EllipticTestGradient EllipticRadiusCutoff
  EllipticDirectionalDerivative EllipticCoordinateVector EllipticGradientTestBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SmoothedGradientEstimate.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation xP := (@euclidean_inner_productP R m).
Local Notation yP := (@euclidean_inner_productP R k).
Local Notation hP := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm xP).
Local Notation NY := (inner_norm yP).
Local Notation NH := (inner_norm hP).
Local Notation GX := (inner_norm_real_norm xP).
Local Notation GY := (inner_norm_real_norm yP).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space xP).
Local Notation XT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variable b : T.
Variable rho : R.
Local Notation V := (metric_open_ball b rho).
Hypothesis hV : forall x, V x -> norm_domain_interior NX V x.
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS V hV).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS V hV).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS V hV).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS V hV).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS V hV).
Variables (f : X -> Y) (M : R).
Local Notation Df := (@current_map_differential R m k V f).
Local Notation norm b0 r := (elliptic_ball_l2_norm b0 r
  (partial_function_total (fun x : T => (Df x : inner_metric_space hP)))).

(** Source for [elliptic_smoothed_gradient_smaller_ball]:
    the inference from the test inequality on p. 541 of
    Federer 5.2.6. Every strictly smaller ball admits a
    cutoff supported in the original inward ball. *)
Theorem elliptic_smoothed_gradient_smaller_ball r :
  0 < r -> r < rho -> 0 <= M -> norm_class_all_orders GX GY V f ->
  (forall w : 'I_m -> 'I_k -> DT, exists a t : R, 0 <= t /\
    is_measure_subset_integral mu V (real_total_integrand (fun x =>
      \sum_(i < m) \sum_(j < k) (Df x (e i) j)*tv (w i j) x)) a%:E /\
    is_measure_subset_integral mu V (real_total_integrand (fun x =>
      \sum_(i < m) \sum_(j < k) (tv (w i j) x)^+2)) (t^+2)%:E /\
    a <= M*t) ->
  (norm b r <= M%:E)%E.
Proof.
move=> hr hrR hM hf hPair.
pose B := metric_open_ball b r.
pose K := @metric_closed_ball R XT b r.
have hBV : B `<=` V by move=> y hy; exact: lt_trans hy hrR.
have hConv y : mdist (b : XT) (y : XT) = mdist b (y : T) by [].
have hKV : K `<=` V by move=> y hy; apply: (le_lt_trans _ hrR); rewrite -hConv.
have hBK : B `<=` K by move=> y hy; apply: ltW; rewrite hConv.
have hC := @elliptic_gradient_hilbert_continuous R m k V f (hf 1%N).
have [d hD] := @elliptic_continuous_field_compact_l2_finite R m H
  (@euclidean_hom_inner_product R m k) hP V K B Df
  (@euclidean_norm_closed_ball_compact R m b r) hKV hBK hC.
pose nu := measure_restrict mu B.
have hn := measure_restrict_is_measure hm B.
have hMeas := @elliptic_restricted_continuous_field_measurable R m H _
  hP V B Df hBV hC.
have hD0 : 0 <= d.
  have h := elliptic_l2_norm_nonnegative hn hMeas.
  by rewrite hD lee_fin in h.
have hIntegral := elliptic_total_l2_squared_integral hn hMeas.
rewrite hD /extended_positive_power (real_power_natural_exponent 2%N hD0) in hIntegral.
have hBM := borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)
  (@metric_open_ball_open R T b r).
have hSquare := (@restricted_integral_zero_extension_iff R T mu hm B _ _ hBM).1 hIntegral.
pose eta := (rho-r)/2.
have hGap : 0 < rho-r by rewrite subr_gt0.
have hEta : 0 < eta by rewrite /eta divr_gt0 // ltr0n.
have hEta' : eta < rho-r by rewrite /eta; lra.
have [chi [L [hChi [hRange [hOne [hK' [hK'V _]]]]]]] :=
  @elliptic_radius_cutoff_exists R m (b : X) r rho eta hr hEta hEta'.
pose C0 := @real_function_support R XT chi.
have hSubset : C0 `<=` V.
  move=> x hx; have h := hK'V x hx.
  by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
pose C := @Build_smooth_compact_set R X NX GX V C0 hSubset hK'.
have hLocal n := @norm_class_open_restriction R X R^o NX NS GX GS setT V chi n
  (fun _ _ => Logic.I) hV (hChi n).
pose F (i : 'I_m) (j : 'I_k) x := Df x (e i) j.
have hF i j : norm_class_all_orders GX GS V (F i j).
  pose v := @elliptic_directional_derivative R m k V (e i) f.
  have hv := @elliptic_directional_derivative_smooth R m k V (e i) f hf.
  pose P := @field_coordinate_functional R k j.
  have hP0 : norm_bounded_linear NY NS P.
    exists 1; split; first exact: ler01.
    move=> y; change (`|y j| <= 1*NY y).
    by rewrite mul1r; exact: euclidean_coordinate_norm_bound.
  move=> q.
  have h := @norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS V
    v P q hP0 (hv q).
  apply: (norm_class_domain_agreement _ h)=> x hx.
  by rewrite /v (@elliptic_directional_derivativeE R m k V (e i) f x hx).
have hW (i : 'I_m) (j : 'I_k) : exists w : DT, forall x, V x -> tv w x = chi x*F i j x.
  have hProd n := @norm_class_scalar_product R X R^o NX NS GX GS V
    chi (F i j) n (hLocal n) (hF i j n).
  have hZero x : ~ smooth_compact_carrier C x -> chi x*F i j x=0.
    by move=> hx; rewrite (@real_function_zero_off_support R XT chi x hx) mul0r.
  exact: (@smooth_test_represents_compact_function R X R^o NX NS GX GS V E ev hE C
    (fun x => chi x*F i j x) hProd hZero).
have hChoice i : exists w : 'I_k -> DT, forall j x, V x -> tv (w j) x = chi x*F i j x.
  have [w hw] := choice (hW i).
  by exists w.
have [w hw] := choice hChoice.
have [a [t [ht [ha [hT hAt]]]]] := hPair w.
pose s x := (NH (Df x))^+2.
have hValue x : s x = \sum_(i < m) \sum_(j < k) (F i j x)^+2 :=
  @elliptic_euclidean_gradient_square R m k (Df x).
have hIEqual x (hx : V x) : (\sum_(i < m) \sum_(j < k) F i j x*tv (w i j) x) = chi x*s x.
  rewrite hValue big_distrr.
  apply: eq_bigr=> i _; rewrite big_distrr.
  by apply: eq_bigr=> j _; rewrite (hw i j x hx) expr2 mulrCA.
have hJEqual x (hx : V x) : (\sum_(i < m) \sum_(j < k) (tv (w i j) x)^+2) = (chi x)^+2*s x.
  rewrite hValue big_distrr.
  apply: eq_bigr=> i _; rewrite big_distrr.
  by apply: eq_bigr=> j _; rewrite (hw i j x hx) exprMn.
have hI := @real_subset_integral_agreement R X mu V _ _ a%:E hIEqual ha.
have hJ := @real_subset_integral_agreement R X mu V _ _ (t^+2)%:E hJEqual hT.
have hPlateau x : B x -> chi x = 1.
  move=> hx; apply: hOne.
  rewrite -inner_metric_distanceE -metric_sym; exact: ltW hx.
have hSq := @elliptic_cutoff_gradient_square_bound R X mu hm B V s chi M t a (d^+2)
  hBV (fun x => sqr_ge0 _) hRange hPlateau hM ht hSquare hI hJ hAt.
change (elliptic_l2_norm nu (partial_function_total
  (fun x : T => (Df x : inner_metric_space hP))) <= M%:E)%E.
rewrite hD lee_fin -(ler_sqr hD0 hM).
exact: hSq.
Qed.
End SmoothedGradientEstimate.
