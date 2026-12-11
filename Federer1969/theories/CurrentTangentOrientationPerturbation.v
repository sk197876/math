(** Federer (1969), 4.3.17(1), p. 458. The actual density
    times the original orienting vector is unchanged by a
    zero-density error. Compare signed ball numerators against
    each fixed covector test on a common compact neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear GrassmannAbbreviations
  EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness FiniteCoordinates FiniteNormEquivalence
  MetricSubsetBackground
  ExteriorGrading AlternatingForms AlternatingPairing PairingSeparation
  PairingLinear CurrentSpaces CurrentDomain CurrentIntegrationCriterion
  NormalTopCoefficient CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws EuclideanFullDomainMeasure
  CurrentOrientationSealed CurrentBallLimitsUP CurrentBallScalarIntegralLimit
  CurrentCompactCovectorTest CurrentMassTestBound CurrentCoefficientNorms
  MultivectorDualSealed NormalisedCurrentSealed SmoothCompactSet
  MetricDensities MetricDensityZero MetricDensityNumericalBounds
  EuclideanBallVolume MeasureUP MeasureBasic MeasurePushforward
  MeasureIntegralUniqueness MeasureSubsetIntegral PartialFunctionUP
  SummableRealFunctionUP CurrentTangentBallNumerator
  CurrentTangentScaledNumerator
  MetricClosedBalls NuRepresentativePlaneRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentOrientationPerturbation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (A_m X R^o m).
Local Notation V := (exterior_power X m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (@normal_top_base_interior R n).
Local Notation UT := (metric_subset (Full : set XT)).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m
  Full hFull).
Local Notation action := (@current_value R h2 n Full hFull m).
Local Notation ev := (@current_test_value R h2 n Full hFull m).
Local Notation mu T hT := (@NormalisedCurrent.measure R h2 n m
  Full hFull T hT).
Local Notation xi T hT := (@NormalisedCurrent.auxiliary_density R h2 n m
  Full hFull T hT).
Local Notation Gamma T hT := (@CurrentOpenAmbientVariation.value
  R h2 n m Full hFull T hT).
Local Notation orient T hT := (@CurrentOrientation.value
  R h2 n m Full hFull T hT).
Local Notation ed := (@MultivectorDual.evaluation R X m).
Variable b : X.
Local Notation a := (@euclidean_full_domain_point R n b).
Local Notation ball r := (@metric_closed_ball R XT (b : XT) r).

(** Source for [current_tangent_full_ball_measure]:
    The closed balls in the full subtype have the same actual measure as
    their Euclidean ambient balls, Federer 4.1.7, p. 357, in the unaltered
    whole-space presentation. *)
Local Lemma current_tangent_full_ball_measure (T : C) (hT : Rep T) r :
  mu T hT (@metric_closed_ball R UT a r) = Gamma T hT (ball r).
Proof.
by rewrite current_open_ambient_variation_actual /measure_pushforward.
Qed.

(** Source for [current_tangent_full_ball_density]: the finite
    density used in p. 458 has the same graph in the ambient
    space and full current-domain point type. *)
Local Lemma current_tangent_full_ball_density (T : C) (hT : Rep T) d :
  partial_function_graph (@metric_density R XT m (Gamma T hT)) b d ->
  partial_function_graph (@metric_density R UT m (mu T hT)) a d.
Proof.
move=> [hU hL].
have e : @metric_ball_density R UT m (mu T hT) a =
    @metric_ball_density R XT m (Gamma T hT) b.
  apply: funext=> r.
  by rewrite /metric_ball_density current_tangent_full_ball_measure.
apply/metric_density_graph.
rewrite /upper_metric_density /lower_metric_density e.
by split.
Qed.

(** Source for [current_tangent_closed_ball_compact]:
    The literal compact carrier of each ambient closed ball. This supports
    Federer 4.3.17(1), pp. 457–458. *)
Local Lemma current_tangent_closed_ball_compact r : @compact XT (ball r).
Proof.
have e : ball r = [set x : XT | NX (x - b) <= r].
  apply/seteqP; split=> x;
    by rewrite /metric_closed_ball /= real_norm_metric_distanceE
      (real_seminorm_subtract hNX.1).
rewrite e.
exact: (@finite_norm_closed_ball_compact R X n (@coordinate_basis R n)
  (@coordinate_basisP R n) NX hNX b r).
Qed.
Local Notation K r := (@Build_smooth_compact_set R X NX hNX Full (ball r%R)
  (fun _ _ => Logic.I) (@current_tangent_closed_ball_compact r%R)).
Local Notation hC r := (compact_closed (@metric_hausdorff R XT)
  (@current_tangent_closed_ball_compact r%R)).
Local Notation Cut r T hT :=
  (@nu_closed_restriction R h2 n m T hT (ball r%R) (hC r)).

(** Source for [current_tangent_weighted_orientation_perturbation]:
    the equality of signed density vectors in the final
    comparison of Federer 4.3.17(1), p. 458. *)
Lemma current_tangent_weighted_orientation_perturbation
    (hU : forall x, Full x -> norm_domain_interior NX Full x)
    (T S : @current_space R h2 n Full hU m)
    (hT : @is_integration_representable_current R h2 n m Full hU T)
    (hS : @is_integration_representable_current R h2 n m Full hU S)
    (hD : @is_integration_representable_current R h2 n m Full hU (T - S))
    (d e : R) (v w : V) :
  partial_function_graph (@metric_density R XT m
    (@CurrentOpenAmbientVariation.value R h2 n m Full hU T hT)) b d%:E ->
  partial_function_graph (@metric_density R XT m
    (@CurrentOpenAmbientVariation.value R h2 n m Full hU S hS)) b e%:E ->
  partial_function_graph (@CurrentOrientation.value R h2 n m Full hU T hT)
    a v ->
  partial_function_graph (@CurrentOrientation.value R h2 n m Full hU S hS)
    a w ->
  @upper_metric_density R XT m
    (@CurrentOpenAmbientVariation.value R h2 n m Full hU (T-S) hD) b = 0%E ->
  d *: v = e *: w.
Proof.
have eh : hU = hFull := Prop_irrelevance _ _.
subst hU.
move=> hThetaT hThetaS hOrientT hOrientS hZero.
apply: pairing_vectors_separate=> y.
rewrite !(bilZl (@pairing_bilinear R X R^o m)) -!MultivectorDual.laws.
case: (eqVneq (d * ed v y) (e * ed w y))=> hNe; first exact hNe.
exfalso.
pose eps := `|d * ed v y - e * ed w y|.
have hE : 0 < eps by rewrite /eps normr_gt0 subr_eq0.
have [phi hPhi] := @current_compact_covector_test_exists R h2 n m
  Full hFull (K 1) y.
have [c [hc hCap]] := @current_test_positive_comass_bound R h2 n m
  Full hFull phi.
have hScaleT := @current_ball_scalar_integral_limit_iff R h2 n m
  Full hFull T hT a y (ed v y).
have hScaleS := @current_ball_scalar_integral_limit_iff R h2 n m
  Full hFull S hS a y (ed w y).
have hLimitT := ((@CurrentOrientation.laws R h2 n m Full hFull T hT).2 a v).1
  hOrientT y.
have hLimitS := ((@CurrentOrientation.laws R h2 n m Full hFull S hS).2 a w).1
  hOrientS y.
have he4 : 0 < eps / 4 by rewrite divr_gt0 ?ltr0n.
have [p [hp hP]] := @current_tangent_scaled_numerator_limit R UT m
  (mu T hT) (real_total_integrand (fun z : UT => ed (xi T hT z) y))
  a d (ed v y) (current_tangent_full_ball_density hThetaT) (hScaleT.1 hLimitT)
  (eps / 4) he4.
have [q [hq hQ]] := @current_tangent_scaled_numerator_limit R UT m
  (mu S hS) (real_total_integrand (fun z : UT => ed (xi S hS z) y))
  a e (ed w y) (current_tangent_full_ball_density hThetaS) (hScaleS.1 hLimitS)
  (eps / 4) he4.
pose eta := (eps / 4) / c.
have hEta : 0 < eta by rewrite /eta divr_gt0.
pose sigma := Gamma (T - S) hD.
have hSigma := @current_open_ambient_variation_measure R h2 n m Full hFull
  (T - S) hD.
have [l [hl hL]] := (@metric_upper_density_zero_iff_small R XT m sigma b
  hSigma).1 hZero eta hEta.
pose t := Num.min (Num.min p q) (Num.min l 1).
have ht : 0 < t by rewrite /t !lt_min hp hq hl ltr01.
pose r := t / 2.
have hr : 0 < r by rewrite /r divr_gt0 ?ltr0n.
have hrt : r < t by rewrite /r; lra.
have htP : t <= Num.min p q by rewrite /t ge_min lexx.
have htQ : t <= Num.min l 1 by rewrite /t ge_min lexx orbT.
have hrP : r < p.
  apply: lt_le_trans hrt (le_trans htP _); by rewrite ge_min lexx.
have hrQ : r < q.
  apply: lt_le_trans hrt (le_trans htP _); by rewrite ge_min lexx orbT.
have hrL : r < l.
  apply: lt_le_trans hrt (le_trans htQ _); by rewrite ge_min lexx.
have hr1 : r <= 1.
  apply: le_trans (ltW hrt) (le_trans htQ _); by rewrite ge_min lexx orbT.
have [J [hIJ hJ]] := hP r hr hrP.
have [I [hII hI]] := hQ r hr hrQ.
have hEqualPhi x : ball r x -> ev phi x = y.
  move=> hx; apply: hPhi; exact: le_trans hx hr1.
have hTVal := @current_tangent_cut_constant_covector_action R h2 n m
  (K r) T hT y phi hEqualPhi.
have hSVal := @current_tangent_cut_constant_covector_action R h2 n m
  (K r) S hS y phi hEqualPhi.
have eJ : action (Cut r T hT) phi = J :=
  EFin_inj (measure_integral_unique hTVal hIJ).
have eI : action (Cut r S hS) phi = I :=
  EFin_inj (measure_integral_unique hSVal hII).
pose s := euclidean_unit_ball_volume R m * r ^+ m.
have hs : 0 < s := metric_ball_density_denominator_positive m hr.
have hSmall : (0 < r < l)%R by apply/andP; split.
have hM := @metric_ball_density_value_bound R XT m sigma b r eta hr
  (hL r hSmall).
have hN : (0 <= sigma (ball r))%E :=
  @measure_nonnegative R XT sigma hSigma (ball r).
have hf : sigma (ball r) \is a fin_num.
  rewrite (ge0_fin_numE hN); exact: le_lt_trans hM (ltry _).
pose z := fine (sigma (ball r)).
have ez : sigma (ball r) = z%:E by rewrite /z fineK.
have hZ : z <= eta * s by move: hM; rewrite ez lee_fin.
have hError := @current_tangent_cut_numerator_difference R h2 n m (K r)
  T S hT hS hD phi c z ez hc (fun x => hCap x Logic.I).
change (is_true
  (`|action (Cut r T hT) phi - action (Cut r S hS) phi| <= c * z)) in hError.
rewrite eJ eI in hError.
have hScaled : `|J / s - I / s| <= eps / 4.
  have hInv : 0 <= s^-1 by rewrite invr_ge0; exact: ltW hs.
  rewrite -mulrBl normrM (ger0_norm hInv) (ler_pdivrMr _ _ hs).
  apply: le_trans hError _.
  have h := ler_wpM2l (ltW hc) hZ.
  by move: h; rewrite mulrA /eta [c * (eps / 4 / c)]mulrC
    divfK ?gt_eqF.
have h1 : `|d * ed v y - J / s| < eps / 4.
  by rewrite -opprB normrN.
have h2' : `|I / s - e * ed w y| < eps / 4 := hI.
have hEps := ler_normD (d * ed v y - J / s)
  ((J / s - I / s) + (I / s - e * ed w y)).
have hMid := ler_normD (J / s - I / s) (I / s - e * ed w y).
have eE : (d * ed v y - J / s) +
    ((J / s - I / s) + (I / s - e * ed w y)) = d * ed v y - e * ed w y.
  ring.
rewrite eE -/eps in hEps.
clear -hE h1 hScaled h2' hMid hEps.
lra.
Qed.
End CurrentTangentOrientationPerturbation.
