(** Giusti (2003), section 10.2, equations (10.28)–(10.31).
    Make the homogeneous comparison a distribution in order
    to apply Federer 5.2.6. A summable coordinate gives a
    distribution of order zero by Federer 4.1.1. *)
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
  SmoothTestTopology SmoothFunctionTopology.
From Federer Require Import EllipticContinuousDensityDistribution MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  RestrictedIntegralIdentity TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpNormLaws TotalScalarPairing.
From GT2001 Require Import SobolevCompactTestLp.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section InteriorIntegrableDensity.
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
Local Notation D := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD :=
  (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation dv := (@distribution_value R X R^o NX NS GX GS U hU).
Local Notation nu := (smooth_function_derivative_seminorm hD).

Hypothesis hUM : measure_measurable mu U.
Local Notation lam := (measure_restrict mu U).
Local Notation hlam := (measure_restrict_is_measure hm U).
Variable f : X -> R^o.
Hypothesis hf : total_scalar_lp lam 1%E f.
Local Notation F p := (fun x : X => f x * tv p x).
Local Notation Nf := (finite_total_scalar_lp_norm lam 1%E f).

Local Lemma scalar_pairing_support_bound (p : DT) B : 0 <= B ->
  (forall x, Num.norm (tv p x) <= B) ->
  exists a : R, is_measure_integral lam (real_total_integrand (F p)) a%:E /\
    Num.norm a <= B*Nf.
Proof.
move=> hB hPt.
have hTest := @gt_7_24_smooth_test_lp R m U hU p 1 (lexx _).
have hAll : measure_almost_everywhere lam [set x : X | Num.norm (tv p x) <= B].
  apply: (@measure_almost_everywhere_mono R X lam hlam setT _ _ (measure_almost_everywhere_true hlam)).
  by move=> x _; exact: hPt.
exact: (@total_scalar_pairing_bounded_factor R X lam hlam f (tv p) B hf hTest.2.1 hB hAll).
Qed.

Local Lemma scalar_density_test_summable p :
  exists a : R, is_measure_integral lam (real_total_integrand (F p)) a%:E.
Proof.
have [K hK] := smooth_test_support_bound hE p.
have hOff x : ~ smooth_compact_carrier K x -> tv p x = 0.
  exact: (smooth_function_compact_support_iff hE K (smooth_test_inclusion hE p)).1 hK x.
have [B [hB hPt]] := @norm_class_zero_compact_bounded R X R^o NX NS GX GS U
  (smooth_compact_carrier K) (tv p) (smooth_compact_is_compact K)
  (smooth_compact_in_domain K) (norm_class_continuous (smooth_test_value_smooth hE p 0%N)).
have hPt0 x : Num.norm (tv p x) <= B.
  case: (pselect (smooth_compact_carrier K x))=> hx; first exact: hPt.
  by rewrite hOff // normr0 ltW.
by have [a [ha _]] := @scalar_pairing_support_bound p B (ltW hB) hPt0; exists a.
Qed.

Theorem giusti_10_28_summable_coordinate_distribution :
  exists T : DD, @is_elliptic_scalar_distribution_density R m U hU T f.
Proof.
have [L hL] := @real_integral_linear_map_exists R X DT lam hlam
  (fun p => F p) (@elliptic_density_pairing_linear R m U hU f) scalar_density_test_summable.
have hCont : open_family_continuous
    (@smooth_test_opens R X R^o NX NS GX GS U E ev hE D hD)
    (norm_open_family GS) L.
  apply: (@distribution_continuity_local_bound R X R^o NX NS GX GS U hU
    E ev hE D hD L).2=> K.
  have hN0 : 0 <= Nf.
    apply: fine_ge0.
    exact: (@total_scalar_lp_norm_nonnegative R X lam hlam _ _ hf.1 hf.2.1).
  exists 0%N, (Num.bound Nf).
  move=> p.
  pose g := smooth_test_step hE K p.
  pose ng := nu K 0%N (smooth_fixed_test_inclusion hE K p).
  have hng : 0 <= ng := smooth_derivative_seminorm_nonnegative
    (smooth_function_derivative_seminorm_laws hD K 0%N) _.
  have hSupport := subspace_representation_member (smooth_fixed_test_space_laws hE K) p.
  have hPt x : Num.norm (tv g x) <= ng.
    case: (pselect (smooth_compact_carrier K x))=> hx.
    - have hBound := smooth_derivative_seminorm_bound
        (smooth_function_derivative_seminorm_laws hD K 0%N)
        (smooth_fixed_test_inclusion hE K p) (leqnn 0%N) hx.
      rewrite (@smooth_derivative_zero_norm R X R^o NX NS GX GS U E ev D hD
        _ x (smooth_compact_in_domain K x hx)) in hBound.
      by rewrite /tv /smooth_test_value /g smooth_test_step_evaluation.
    have e0 : tv g x = 0.
      rewrite /tv /smooth_test_value /g smooth_test_step_evaluation.
      exact: (smooth_function_compact_support_iff hE K _).1 hSupport x hx.
    by rewrite e0 normr0.
  have [a [ha hA]] := @scalar_pairing_support_bound g ng hng hPt.
  have e0 := EFin_inj (measure_integral_unique (hL g) ha).
  rewrite -/g e0.
  apply: le_trans hA _.
  rewrite mulrC.
  exact: (@ler_wpM2r R ng hng _ _ (ltW (archi_boundP hN0))).
have [T hT] := continuous_real_dual_represents
  (@distribution_test_topology_laws R X R^o NX NS GX GS U hU).1 hCont.
exists T=> p.
have e0 : dv T p = L p by rewrite /dv /distribution_value hT.
rewrite e0.
exact: ((@restricted_integral_zero_extension_iff R X mu hm U _ _ hUM).1 (hL p)).
Qed.
End InteriorIntegrableDensity.
