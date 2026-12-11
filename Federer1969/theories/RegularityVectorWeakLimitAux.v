(** Federer (1969), 5.2.2, p. 533, as used in 5.2.15, p. 557: the
    scalar ingredients of the componentwise application of 5.2.2.
    A sequence of functions continuous on an open set U and converging
    uniformly on U to a continuous function w converges against every
    test of D(U, R) to the distribution with density w of 4.1.1,
    p. 346; the coordinates of a linear map L in Hom(R^m, R^(n-m))
    control the norm of 1.7.9, p. 35. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext InnerNorm HilbertFormCompactness
  RealNormUP NormMetric RealMetricBackground NormDifferentialUP
  NormDifferentialLocal NormBoundedLinearTopology NormClassOneUP NormRegularity
  NormRegularityLocal NormRegularityOperations NormRegularityBilinear
  SmoothCompactSet ContinuousMultilinearSealed Distributions
  SmoothTestSpaces SmoothTestEvaluation SmoothFunctionSupport
  SmoothFunctionSeminormFamily SmoothDerivativeSeminormUP
  SmoothFunctionDerivativesUP SmoothFunctionSpaceUP SmoothFunctionSpaceLaws
  LinearSubspaceRepresentationUP ContinuousRealDual DistributionLocalBound
  RealIntegralLinearMapExistence NormCompactScalarSummability
  RealTotalCharacteristicBounds EllipticDistributionLimitUP
  EllipticScalarDensityLimit MeasureUP MeasureIntegralUP
  MeasureIntegralUniqueness MeasureSubsetIntegral RealSubsetIntegralGraph
  SummableRealFunctionUP SummableRealArithmetic BorelRegularMeasureUP
  TopologicalBorel MeasureBasic NormCompactFunctionBound MeasureFiniteClosure
  OpenFamilyTopologyUP NormOpenTopology
  SmoothTestTopology SmoothFunctionTopology
  EllipticContinuousDensityDistribution VectorDaniellPairingMeasurability.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UniformDistributionLimit.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation XT := (real_norm_metric_space GX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation E := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hE := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS U hU).

(** Source for [regularity_density_total_integral]: Federer 4.1.1,
    p. 346, the integral over U of a density against a test is its
    integral over R^m, since the test vanishes off U. *)
Lemma regularity_density_total_integral (T : DD) (h : X -> R^o)
    (phi : DT) :
  @is_elliptic_scalar_distribution_density R m U hU T h ->
  is_measure_integral mu (real_total_integrand (fun x => h x * tv phi x))
    (dv T phi)%:E.
Proof.
move=> hT.
have hV x : ~ U x -> h x * tv phi x = 0.
  move=> hx.
  have h0 := @smooth_test_value_outside R X R^o NX NS GX GS U E ev hE phi
    x hx.
  by change (tv phi x = 0) in h0; rewrite h0 mulr0.
exact: (@real_subset_integral_total R X mu U _ _ (dv T phi)%:E
  (fun _ _ => erefl _) hV).1 (hT phi).
Qed.

(** Source for [regularity_uniform_distribution_limit]: Federer 5.2.2,
    p. 533, the hypothesis on the test integrals, for a sequence of
    continuous functions converging uniformly on U to a continuous
    function w; the limit distribution has density w, 4.1.1, p. 346. *)
Lemma regularity_uniform_distribution_limit (f : nat -> X -> R^o)
    (w : X -> R^o) :
  (forall i, norm_class GX GS U (f i) 0%N) -> norm_class GX GS U w 0%N ->
  (forall e, 0 < e -> exists N, forall i, (N <= i)%N ->
    forall x, U x -> `|f i x - w x| < e) ->
  exists T : DD, @is_elliptic_scalar_distribution_density R m U hU T w /\
    @is_elliptic_scalar_distribution_limit R m U hU T f.
Proof.
move=> hf hw hcvg.
have [T hT] := @elliptic_continuous_density_distribution R m U hU w hw.
have hEx i : exists Ti : DD,
    @is_elliptic_scalar_distribution_density R m U hU Ti (f i).
  exact: (@elliptic_continuous_density_distribution R m U hU (f i) (hf i)).
have [Tf hTf] := choice hEx.
exists T; split=> // phi.
exists (fun i => dv (Tf i) phi); split; first by move=> i; exact: hTf i phi.
apply: real_line_cvg_eps=> eps heps.
have [K hK] := smooth_test_support_bound hE phi.
have hOff x : ~ smooth_compact_carrier K x -> tv phi x = 0.
  exact: (smooth_function_compact_support_iff hE K
    (smooth_test_inclusion hE phi)).1 hK x.
have hKc := smooth_compact_is_compact K.
have hKU : smooth_compact_carrier K `<=` U := smooth_compact_in_domain K.
have hp0 : norm_class_zero NX NS U (tv phi).
  exact: norm_class_continuous (smooth_test_value_smooth hE phi 0%N).
have [C [hC0 hC]] := @norm_class_zero_compact_bounded R X R^o NX NS GX GS
  U (smooth_compact_carrier K) (tv phi) hKc hKU hp0.
have hKm : measure_measurable mu (smooth_compact_carrier K).
  have hClosed := compact_closed (@metric_hausdorff R XT) hKc.
  have hCm := measure_measurable_complement
    (@euclidean_distribution_measure_open R m _ (closed_openC hClosed)).
  by rewrite setCK in hCm.
have hKfin := @euclidean_distribution_measure_compact_finite R m
  (smooth_compact_carrier K) hKc.
have hK0 := measure_nonnegative hm (smooth_compact_carrier K).
pose mass := fine (mu (smooth_compact_carrier K)).
have hMass : mu (smooth_compact_carrier K) = mass%:E.
  by rewrite /mass fineK // ge0_fin_numE.
have hmass : 0 <= mass by rewrite -lee_fin -hMass.
have hCm0 : 0 < C * mass + 1 by rewrite ltr_wpDl // mulr_ge0 // ltW.
pose e := eps / (C * mass + 1).
have he : 0 < e by rewrite divr_gt0.
have [N hN] := hcvg e he.
exists N=> i hi.
have hIi := regularity_density_total_integral phi (hTf i).
have hIw := regularity_density_total_integral phi hT.
have hSub := real_total_integral_subtract hm hIi hIw.
have heC : 0 < e * C by rewrite mulr_gt0.
have hOn x : smooth_compact_carrier K x ->
    `|f i x * tv phi x - w x * tv phi x| <= e * C.
  move=> hx; rewrite -mulrBl normrM.
  apply: ler_pM; [exact: normr_ge0|exact: normr_ge0| |exact: hC].
  exact: ltW (hN i hi x (hKU x hx)).
have hOut x : ~ smooth_compact_carrier K x ->
    f i x * tv phi x - w x * tv phi x = 0.
  by move=> hx; rewrite hOff // !mulr0 subrr.
have h1 := real_total_integral_supported_upper_bound hm hKm heC hSub
  (fun x hx => le_trans (ler_norm _) (hOn x hx)) hOut.
have hNeg := real_total_integral_scale hm (-1) hSub.
have hN1 x : smooth_compact_carrier K x ->
    -1 * (f i x * tv phi x - w x * tv phi x) <= e * C.
  move=> hx; rewrite mulN1r.
  have hn := ler_norm (- (f i x * tv phi x - w x * tv phi x)).
  by rewrite normrN in hn; exact: le_trans hn (hOn x hx).
have hN0 x : ~ smooth_compact_carrier K x ->
    -1 * (f i x * tv phi x - w x * tv phi x) = 0.
  by move=> hx; rewrite hOut // mulr0.
have h2 := real_total_integral_supported_upper_bound hm hKm heC hNeg
  hN1 hN0.
rewrite hMass -EFinM lee_fin in h1.
rewrite hMass -EFinM lee_fin mulN1r in h2.
have hAbs : `|dv (Tf i) phi - dv T phi| <= e * C * mass.
  by rewrite ler_norml h1 andbT lerNl.
apply: le_lt_trans hAbs _.
apply: (@lt_le_trans _ _ (e * (C * mass + 1))).
  by rewrite -mulrA ltr_pM2l // ltrDl.
by rewrite /e divfK // gt_eqF.
Qed.
End UniformDistributionLimit.
