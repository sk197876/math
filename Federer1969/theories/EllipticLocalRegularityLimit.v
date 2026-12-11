(** Federer (1969), 5.2.6, p. 541. The regularizations
    converge on each prescribed inner ball. The local
    limit is smooth, represents the original restricted
    distributions, and has the original gradient bound. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets constructive_ereal topology lra.
From Federer Require Import Hom NormMetric EllipticSystemForms GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanCoordinateMetric FieldCoordinateFunctional EuclideanLebesgueDimensions
  InnerNorm InnerMetric InnerNormInequalities HilbertFormCompactness RealNormUP
  NormDifferentialUP NormDifferentialLocal NormDifferentialFiniteCalculus NormRegularity
  NormMetricScaleContinuity NormOpenDomainLaws CoveringFamilyUP MetricClosedBalls
  RealMetricBackground SymmetricForms SymmetricOperatorNorm Distributions SmoothTestSpaces SmoothTestEvaluation
  CurrentMapDifferential MeasureSubsetIntegral SummableRealFunctionUP MeasureRestriction PartialFunctionBasic
  EllipticDistributionSystem EllipticDistributionLimitUP EllipticInwardBalls EllipticLocalSmoothingBalls
  EllipticRegularizedScalarWords EllipticSmoothingWeakLimit EllipticScalarRestriction
  EllipticJetBallNorm EllipticGradientJetNorm EllipticUniformWordBounds EllipticRegularizedWordEstimates
  EllipticScalarWordWeakLimit EllipticScalarGradient EllipticCoordinateVector
  EllipticCoordinateLimitClass EllipticGradientCoordinateLimits EllipticLocalMeasurability
  EllipticTestGradient EllipticL2 EllipticL2LimitBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LocalRegularityLimit.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation hS := (@elliptic_scalar_gradient_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation HT := (inner_metric_space hS).
Local Notation HH := (inner_metric_space hH).
Local Notation S := (real_line_metric R).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation e := (@coordinate_basis R m).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation E W hW := (@distribution_smooth_space R X R^o NX NS GX GS W hW).
Local Notation ev W hW := (@distribution_smooth_value R X R^o NX NS GX GS W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X R^o NX NS GX GS W hW).
Local Notation DT W hW := (@distribution_test_space R X R^o NX NS GX GS W hW).
Local Notation DD W hW := (@distribution_space R X R^o NX NS GX GS W hW).
Local Notation tv W hW := (@distribution_test_value R X R^o NX NS GX GS W hW).
Local Notation dv W hW := (@distribution_value R X R^o NX NS GX GS W hW).
Local Notation D W := (@current_map_differential R m k W).
Local Notation grad W u := (fun x : T => (elliptic_scalar_gradient W u x : HT)).
Variable b : T.
Variables r rho : R.
Local Notation U := (metric_open_ball b rho).
Local Notation W := (metric_open_ball b r).
Local Notation hU := (@elliptic_euclidean_ball_interior R m b rho).
Local Notation hW := (@elliptic_euclidean_ball_interior R m b r).
Variables (A : S_m H R^o 2) (c M gamma : R) (Dist : 'I_k -> DD U hU).

(** Source for [elliptic_local_regular_density]: the
    conclusion on any smaller ball in Federer 5.2.6,
    p. 541. All derivatives have limits given by 5.2.2,
    and Fatou's lemma preserves the full matrix square
    norm with the original constant. *)
Theorem elliptic_local_regular_density :
  0 < r -> forall hrR : r < rho, c <= M ->
  (symmetric_operator_norm GH.1 NS A <= M%:E)%E ->
  is_strong_ellipticity_bound A c ->
  @is_elliptic_distributional_equation R m k U hU A Dist ->
  @has_elliptic_distributional_gradient_bound R m k U hU Dist gamma ->
  let hWU := fun x (hx : W x) => (lt_trans hx hrR) in
  exists F : X -> Y, norm_class_all_orders GX GY W F /\
    (forall j, @is_elliptic_scalar_distribution_density R m W hW
      (@elliptic_restrict_scalar_distribution R m W U hW hU hWU (Dist j)) (fun x => F x j)) /\
    (elliptic_ball_l2_norm b r (partial_function_total (fun x : T => (D W F x : HH))) <= gamma%:E)%E.
Proof.
move=> hr hrR hcM hM hStrong hEq hGamma.
move=> hWU.
pose r0 := (r+rho)/2.
pose r1 := (r+r0)/2.
pose V := metric_open_ball b r0.
pose B := metric_open_ball b r1.
pose K := @metric_closed_ball R XT b ((r0+rho)/2).
have hr0 : 0 < r0 by rewrite /r0; lra.
have hr0R : r0 < rho by rewrite /r0; lra.
have hr1 : 0 < r1 by rewrite /r1; lra.
have hr01 : r1 < r0 by rewrite /r1 /r0; lra.
have hr12 : r < r1 by rewrite /r1 /r0; lra.
have hr0' : r < r0 := lt_trans hr12 hr01.
have hBV : B `<=` V by move=> x hx; exact: lt_trans hx hr01.
have hWV : W `<=` V by move=> x hx; exact: lt_trans hx hr0'.
have hKV : metric_closed_ball b r `<=` V by move=> x hx; exact: le_lt_trans hx hr0'.
have [T1 [eps [f [he [hEps [hExt [hF [hNext [hHarm [hNorm hAction]]]]]]]]]] :=
  @elliptic_regularized_families_on_inner_ball R m k b r0 rho A Dist gamma hr0 hr0R hEq hGamma.
have hNormJet n : (@elliptic_jet_ball_l2_norm R m k V (f n [::]) 1%N b r1 <= gamma%:E)%E.
  rewrite (@elliptic_first_jet_ball_gradient_norm R m k V (f n [::]) (hF n [::]) b r1 hBV).
  exact: hNorm n r1 hr1 hr01.
have [C [hC hBound]] := @elliptic_uniform_positive_word_bounds R m k V A f c M gamma
  b r r1 hr hr12 hBV hcM hGamma.1 hM hStrong hHarm hF hNext hNormJet.
pose q j s := @elliptic_restrict_scalar_distribution R m W setT hW hFull (fun _ _ => Logic.I)
  (@elliptic_distribution_word R m (T1 j) s).
have hChoose (j : 'I_k) : exists g : X -> R^o, norm_class_all_orders GX GS W g /\
    @is_elliptic_scalar_distribution_density R m W hW (q j [::]) g /\
    @elliptic_compact_uniform_limit_on R T HT W
      (fun n => grad W (fun y => f n [::] y j)) (grad W g).
  have [hClass [hCompat [hHold hSquare]]] :=
    @elliptic_regularized_scalar_word_bounds R m k V b r hW f C j hKV hC hF hNext hBound.
  have hLimit s := @elliptic_scalar_smoothing_weak_limit R m W hW
    (@elliptic_distribution_word R m (T1 j) s) (fun n x => f n s x j) eps he hEps (fun n p => hAction n s j p).
  have [g [hg [hDens [_ hGrad]]]] := @elliptic_scalar_words_of_weak_limits R m W hW
    (fun n s x => f n s x j) (q j) hClass hCompat hHold hSquare hLimit.
  exists (g [::]); split; first exact: hg.
  split; [exact: hDens|exact: hGrad].
have [g hg] := choice hChoose.
have [F [hSmooth [hValues hGrad]]] := @elliptic_vector_of_scalar_fields R m k W g hW
  (fun j => (hg j).1).
exists F; split=> //; split.
- move=> j p.
  pose pU := @elliptic_extend_scalar_test R m W U hW hU hWU p.
  pose pT := @elliptic_extend_scalar_test R m W setT hW hFull (fun _ _ => Logic.I) p.
  have hPU := @elliptic_extend_scalar_test_values R m W U hW hU hWU p.
  have hPT := @elliptic_extend_scalar_test_values R m W setT hW hFull (fun _ _ => Logic.I) p.
  have hWK x (hx : W x) : K x.
    have hR : r < (r0+rho)/2 by rewrite /r0; lra.
    exact: ltW (lt_trans hx hR).
  have hOff x : ~ K x -> tv setT hFull pT x=0.
    move=> hx.
    rewrite hPT.
    exact: (@smooth_test_value_outside R X R^o NX NS GX GS W (E W hW) (ev W hW) (hE W hW)
      p x (fun h => hx (hWK x h))).
  have hExt' := hExt j pT pU hOff (fun x _ => eq_trans (congr1 (fun f => f x) hPU)
    (esym (congr1 (fun f => f x) hPT))).
  have hI := (hg j).2.1 p.
  have hEval := @elliptic_restrict_scalar_distribution_value R m W setT hW hFull
    (fun _ _ => Logic.I) (T1 j) p.
  change (dv W hW (q j [::]) p = dv setT hFull (T1 j) pT) in hEval.
  rewrite hEval hExt' in hI.
  change (is_measure_subset_integral mu W (real_total_integrand (fun x => F x j*tv W hW p x))
    (dv W hW (@elliptic_restrict_scalar_distribution R m W U hW hU hWU (Dist j)) p)%:E).
  rewrite (@elliptic_restrict_scalar_distribution_value R m W U hW hU hWU (Dist j) p).
  have hFun : (fun x => F x j*tv W hW p x) = (fun x => g j x*tv W hW p x).
    by apply: funext=> x; rewrite hValues.
  by rewrite hFun.
- pose Df n (x : T) := (D V (f n [::]) x : HH).
  pose DF (x : T) := (D W F x : HH).
  have hDM n := @elliptic_restricted_continuous_field_measurable R m H _
    hH V W (Df n) hWV (elliptic_gradient_hilbert_continuous (hF n [::] 1%N)).
  have hFM := @elliptic_restricted_continuous_field_measurable R m H _
    hH W W DF (fun _ h => h) (elliptic_gradient_hilbert_continuous (hSmooth 1%N)).
  apply: (@elliptic_l2_limit_bound R T mu H _ hH W Df DF gamma
    (euclidean_lebesgue_is_measure R m) hDM hFM _ (fun n => hNorm n r hr hr0')).
  move=> x hx.
  apply: elliptic_matrix_coordinate_limit=> i j.
  have hPoint := @elliptic_compact_uniform_pointwise R T HT W _ _
    ((hg j).2.2) x hx.
  pose evalCoord (L : HT) := (L (e i) : S).
  have hContinuous : continuous evalCoord.
    apply: (@metric_fixed_lipschitz_continuous R HT S evalCoord (NX (e i))
      (inner_norm_nonnegative hX _))=> L1 L2.
    rewrite real_line_metric_distanceE inner_metric_distanceE /evalCoord mulrC.
    have hEval : (L1-L2) (e i) = L1 (e i)-L2 (e i).
      by rewrite -[(-L2)%R]scaleN1r hom_addE hom_scaleE scaleN1r.
    rewrite -hEval.
    exact: (@elliptic_scalar_gradient_apply_bound R m (L1-L2) (e i)).
  have hFilter : Filter (\oo : set_system nat) by typeclasses eauto.
  have hCvg := @continuous_cvg nat HT S \oo hFilter _ evalCoord _
    (hContinuous (grad W (g j) x)) hPoint.
  have hSame n : evalCoord (grad W (fun y => f n [::] y j) x) = Df n x (e i) j.
    pose P := @field_coordinate_functional R k j.
    have hP : norm_bounded_linear NY NS P.
      exists 1; split; first exact: ler01.
      move=> y; change (`|y j| <= 1*NY y).
      by rewrite mul1r; exact: euclidean_coordinate_norm_bound.
    have hFullD := @current_map_differential_actual R m k V (f n [::]) (hF n [::]) x (hWV x hx).
    have hProj := norm_differential_postcompose GX hFullD hP.
    have hLoc := @norm_differential_restrict R X R^o NX NS V W
      (fun y => P (f n [::] y)) x (hom_comp P (Df n x)) hWV
      (@elliptic_euclidean_ball_interior R m b r x hx) hProj.
    rewrite /evalCoord (elliptic_scalar_gradient_correct hLoc) hom_compE.
    reflexivity.
  have hSeq : (fun n => evalCoord (grad W (fun y => f n [::] y j) x)) = (fun n => (Df n x (e i) j : S)).
    by apply: funext=> n; exact: hSame.
  rewrite /comp hSeq in hCvg.
  by rewrite /DF (hGrad x hx).
Qed.
End LocalRegularityLimit.
