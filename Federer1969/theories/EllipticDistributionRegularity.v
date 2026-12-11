(** Federer (1969), 5.2.6, pp. 540–541. A system of
    scalar distributions satisfying the constant
    elliptic equation and the common gradient test
    estimate is represented by a harmonic function
    with the same square-norm bound on its gradient. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets constructive_ereal topology lra.
From Federer Require Import Hom HomSpaceNormTopology GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts ScalarInnerProduct
  EuclideanCoordinateMetric FieldCoordinateFunctional EuclideanLebesgueDimensions
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormDifferentialUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormRegularity NormRegularityLinearMaps
  CoveringFamilyUP MetricClosedBalls SymmetricForms SymmetricFormInner SymmetricOperatorNorm
  SymmetricFormOperatorHilbertBound CurrentMapDifferential
  Distributions BorelRegularMeasureUP MeasureRestriction PartialFunctionBasic
  MeasureIntegralUniqueness RealSubsetIntegralAgreement RestrictedIntegralIdentity
  SummableRealFunctionUP ExtendedPositivePowerOrder EllipticL2 EllipticL2SquaredIntegral
  EllipticSystemForms ConstantEllipticHarmonic EllipticDistributionSystem EllipticDistributionLimitUP
  EllipticInwardBalls EllipticLocalRegularityLimit
  EllipticPatchBallDensities EllipticBallExhaustionNorm EllipticLocalMeasurability
  EllipticTestGradient EllipticDensityDifferentialAction EllipticScalarGradient
  EllipticSmoothingWeakEquation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Federer526.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation HH := (inner_metric_space hH).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation e := (@coordinate_basis R m).
Variables (b : T) (rho : R).
Local Notation U := (metric_open_ball b rho).
Local Notation hU := (@elliptic_euclidean_ball_interior R m b rho).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation D V := (@current_map_differential R m k V).
Variables (A : S_m H R^o 2) (c M gamma : R) (Dist : 'I_k -> DD).

(** Source for [federer_5_2_6]: Federer 5.2.6, pp. 540–541,
    the existence of a smooth harmonic vector density for the
    original component distributions. Its actual derivative
    has Lebesgue square norm at most gamma on U(b,rho). *)
Theorem federer_5_2_6 :
  0 < rho -> c <= M ->
  (symmetric_operator_norm GH.1 NS A <= M%:E)%E ->
  is_strong_ellipticity_bound A c ->
  @is_elliptic_distributional_equation R m k U hU A Dist ->
  @has_elliptic_distributional_gradient_bound R m k U hU Dist gamma ->
  exists g : X -> Y, is_constant_elliptic_harmonic U A g /\
    (elliptic_ball_l2_norm b rho (partial_function_total (fun x : T => (D U g x : HH))) <= gamma%:E)%E /\
    forall j, @is_elliptic_scalar_distribution_density R m U hU (Dist j) (fun x => g x j).
Proof.
move=> hR hcM hM hStrong hEq hG.
have hHalf : 0 < rho/2 by rewrite divr_gt0 // ltr0n.
have [eps [he [hMono hSmall]]] := @elliptic_positive_radii_decrease R (rho/2) hHalf.
pose r n := rho-eps n.
pose W n := metric_open_ball b (r n).
have hr0 n : 0 < r n.
  have h := (andP (he n)).2; rewrite /r; lra.
have hr n : r n < rho by rewrite /r ltrBlDr ltrDl; exact: (andP (he n)).1.
have hMonoR n l (h : (n<=l)%N) : r n<=r l.
  rewrite /r lerD2l lerN2.
  exact: (@hMono n l h).
have hCof s (hs : s<rho) : exists n, forall i, (n<=i)%N -> s<r i.
  have hGap : 0 < rho-s by rewrite subr_gt0.
  have [n hn] := @hSmall (rho-s) hGap.
  exists n=> i hi; have hh := hn i hi; rewrite /r; lra.
have hChoose n := @elliptic_local_regular_density R m k b (r n) rho A c M gamma Dist
  (hr0 n) (hr n) hcM hM hStrong hEq hG.
have [f hf] := choice hChoose.
have hCofOnce s (hs : s<rho) : exists n, s<r n.
  have [n hn] := @hCof s hs.
  exists n; exact: hn n (leqnn n).
have [g [hg [hOn hAction]]] := @elliptic_patch_inner_ball_densities R m k b rho r hR hr Dist f
  hMonoR hCofOnce
  (fun n => (hf n).1) (fun n => (hf n).2.1).
pose hgrad (V : set X) (f0 : X -> Y) (x : T) := (D V f0 x : HH).
have hWU n x (hx : W n x) : U x := lt_trans hx (hr n).
have hMset n := borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)
  (@metric_open_ball_open R T b (r n)).
have hGClass := elliptic_gradient_hilbert_continuous (hg 1%N).
have hMeas := @elliptic_restricted_continuous_field_measurable R m H _ hH U U
  (D U g) (fun _ h => h) hGClass.
have hLocalNorm n : (elliptic_ball_l2_norm b (r n) (partial_function_total (hgrad U g)) <= gamma%:E)%E.
  pose nu := measure_restrict mu (W n).
  have hn := measure_restrict_is_measure hm (W n).
  have hGmeas := @elliptic_restricted_continuous_field_measurable R m H _ hH U (W n)
    (D U g) (hWU n) hGClass.
  have hFmeas := @elliptic_restricted_continuous_field_measurable R m H _ hH (W n) (W n)
    (D (W n) (f n)) (fun _ h => h) (elliptic_gradient_hilbert_continuous ((hf n).1 1%N)).
  have hLocal x (hx : W n x) : D U g x=D (W n) (f n) x.
    have h := @current_map_differential_actual R m k U g hg x (hWU n x hx).
    have hRestrict := @norm_differential_restrict R X Y NX NY U (W n) g x (D U g x)
      (hWU n) (@elliptic_euclidean_ball_interior R m b (r n) x hx) h.
    have hEqD := @norm_differential_domain_agreement R X Y NX NY GX (W n) g (f n) x (D U g x)
      (hOn n) hRestrict.
    exact: esym (@current_map_differential_unique R m k (W n) (f n) x _ hEqD).
  have hJg := @elliptic_total_l2_squared_integral R T nu H _ hH (hgrad U g) hn hGmeas.
  have hJf := @elliptic_total_l2_squared_integral R T nu H _ hH (hgrad (W n) (f n)) hn hFmeas.
  have hIg := (@restricted_integral_zero_extension_iff R T mu hm (W n) _ _ (hMset n)).1 hJg.
  have hIf := (@restricted_integral_zero_extension_iff R T mu hm (W n) _ _ (hMset n)).1 hJf.
  have hA x (hx : W n x) : (inner_norm hH (D (W n) (f n) x))^+2=(inner_norm hH (D U g x))^+2.
    by rewrite hLocal.
  have hIf' := @real_subset_integral_agreement R T mu (W n) _ _ _ hA hIf.
  have hSq := measure_integral_unique hIg hIf'.
  have h0g := elliptic_l2_norm_nonnegative hn hGmeas.
  have h0f := elliptic_l2_norm_nonnegative hn hFmeas.
  have h2 : (0 < 2 :> R)%R by rewrite ltr0n.
  have hNorms : (elliptic_l2_norm nu (partial_function_total (hgrad U g)) <=
    elliptic_l2_norm nu (partial_function_total (hgrad (W n) (f n))))%E.
    by rewrite -(@extended_positive_power_order_embedding R _ _ 2 h0g h0f h2) hSq.
  exact: le_trans hNorms (hf n).2.2.
have hWholeNorm := @elliptic_increasing_domain_l2_bound R T H _ hH mu hm U W
  (hgrad U g) gamma hMset hWU (fun x hx => @hCof (mdist b x) hx) hMeas hLocalNorm.
exists g; split; last by split.
apply: (@elliptic_system_harmonic_from_test_actions R m k U U hU hU A Dist g (fun _ p => p)).
- exact: hg.
- exact: hEq.
- by move=> i j l p.
move=> i j p.
pose P := @field_coordinate_functional R k j.
have hP : norm_bounded_linear NY NS P.
  exists 1; split; first exact: ler01.
  move=> y; change (`|y j| <= 1*NY y).
  by rewrite mul1r; exact: euclidean_coordinate_norm_bound.
have hClass := @norm_class_postcompose_linear R X Y R^o NX NY NS GX GY GS
  U g P 1%N hP (hg 1%N).
have hI := @elliptic_density_directional_action R m U hU (fun x => g x j) (Dist j)
  (e i) hClass (hAction j) p.
apply: (@real_subset_integral_agreement R X mu U _ _ _ _ hI)=> x hx.
have hDiff := @current_map_differential_actual R m k U g hg x hx.
have hEval := norm_differential_postcompose GX hDiff hP.
by rewrite (elliptic_scalar_gradient_correct hEval) hom_compE.
Qed.
End Federer526.

Section Federer526StronglyElliptic.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation HH := (inner_metric_space hH).
Variables (b : T) (rho : R).
Local Notation U := (metric_open_ball b rho).
Local Notation hU := (@elliptic_euclidean_ball_interior R m b rho).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation D := (@current_map_differential R m k U).
Variables (A : S_m H R^o 2) (gamma : R) (Dist : 'I_k -> DD).

(** Source for [federer_5_2_6_strongly_elliptic]: Federer 5.2.6,
    pp. 540–541, with the strongly elliptic form of 5.2.5.
    The lower bound is part of strong ellipticity. The finite
    Hilbert bound of 1.10.6 supplies the upper coefficient bound. *)
Theorem federer_5_2_6_strongly_elliptic :
  0 < rho -> is_strongly_elliptic_form A ->
  @is_elliptic_distributional_equation R m k U hU A Dist ->
  @has_elliptic_distributional_gradient_bound R m k U hU Dist gamma ->
  exists g : X -> Y, is_constant_elliptic_harmonic U A g /\
    (elliptic_ball_l2_norm b rho (partial_function_total (fun x : T => (D g x : HH))) <= gamma%:E)%E /\
    forall j, @is_elliptic_scalar_distribution_density R m U hU (Dist j) (fun x => g x j).
Proof.
move=> hR [c hc] hEq hGrad.
have [d [basis hBasis]] := @hom_space_finite_basis R X Y m
  (@coordinate_basis R m) (@coordinate_basisP R m) k
  (@coordinate_basis R k) (@coordinate_basisP R k).
pose hScalar := scalar_inner_productP R.
pose L := (((2 : R)^+2) * (Num.sqrt ((2`!)%:R : R))^-1) *
  symmetric_form_norm hH hScalar hBasis 2%N A.
have hSource := @symmetric_operator_norm_hilbert_bound R H R^o _ _ hH hScalar
  d basis hBasis 2%N A.
have hScalarNorm : inner_norm hScalar = NS.
  apply: funext=> x; exact: scalar_inner_normE.
have hBound : (symmetric_operator_norm GH.1 NS A <= L%:E)%E.
  rewrite -hScalarNorm; exact hSource.
pose M := Num.max c L.
have hcM : c<=M by rewrite /M le_max lexx.
have hLM : (L%:E<=M%:E)%E by rewrite lee_fin /M le_max lexx orbT.
exact: (@federer_5_2_6 R m k b rho A c M gamma Dist
  hR hcM (le_trans hBound hLM) hc hEq hGrad).
Qed.
End Federer526StronglyElliptic.
