(** Federer (1969), 4.1.31, p. 390:
    the ACTUAL original normalized orientation
    can be checked on an original
    open neighbourhood of the point.
    Its exact partial graph is transported
    through genuine positive finite ball integrals;
    an almost-everywhere substitute domain is
    never used as its definition. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import MetricSubsetBackground ExtendedRealOrderTopology
  ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms
  CurrentCoefficientNorms CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  CurrentMultivectorDual MultivectorDualSealed NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentOpenRestriction CurrentOpenRestrictionVariation CurrentBallLimitsUP
  CurrentOrientationSealed CurrentLocalOpenTraceRepresentation
  CurrentLocalOpenTraceDensity CurrentOpenTraceIntegral CurrentOpenTraceBallGeometry
  CurrentBallScalarIntegralLimit BallIntegralImageLocality
  OpenSubtypeTraceMeasure MeasureImagePullback
  PartialFunctionUP PartialFunctionPrecomposition PartialZeroExtension
  MeasureDensityTransfer MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence SummableRealFunctionUP CovariantMeasureImage
  MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section OriginalOrientationOpenLocality.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (A_m X R^o m).
Local Notation E := (exterior_power X m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ed := (@MultivectorDual.evaluation R X m).
Variables W U : set X.
Hypothesis hW : forall x,W x->norm_domain_interior NX W x.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Hypothesis hWU : W `<=` U.
Local Notation WT := (metric_subset (W : set XT)).
Local Notation UT := (metric_subset (U : set XT)).
Local Notation inc := (@current_open_domain_inclusion R n W U hWU).
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation S := (@current_open_restriction R h2 n m W U hW hU hWU T).
Hypothesis hSmall : @is_integration_representable_current R h2 n m W hW S.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation nu := (@NormalisedCurrent.measure R h2 n m W hW S hSmall).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation eta := (@NormalisedCurrent.auxiliary_density R h2 n m W hW S hSmall).
Local Notation tau := (@open_subtype_trace_measure R XT W U hWU mu).

(** Source for [current_ball_scalar_open_locality]:
    the original scalar quotient limit on
    an open restriction gives the same
    original limit for T at that
    point, by 4.1.7, p. 357,
    supporting the postscript of 4.1.31,
    p. 390. All L1 membership and
    denominator qualifications are retained. *)
Theorem current_ball_scalar_open_locality (b : WT) (y : Y) (l : R) :
  @is_current_ball_scalar_limit R h2 n m W hW S hSmall y b l ->
  @is_current_ball_scalar_limit R h2 n m U hU T hT y (inc b) l.
Proof.
move=> hLimit.
have hTrace := @current_local_open_restriction_variation R h2 n m
  W U hW hU hWU T hT hSmall.
have hLocus := @current_local_trace_locus_measurable R h2 n m W U hW hU T hT.
have hMu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT)).
have hNu := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m W hW S hSmall)).
have hDensity := @current_local_open_density_almost_equal R h2 n m
  W U hW hU hWU T hT hSmall.
have [cap [hCap hBallImage]] := @current_open_trace_small_ball_image R n W U hW hWU b.
pose f := fun z : UT=>ed (xi z) y.
pose g := fun z : WT=>ed (eta z) y.
have hAlmost : measure_almost_equal nu (real_total_integrand g)
    (real_total_integrand (fun z : WT=>f (inc z))).
  apply: (@measure_almost_everywhere_mono R WT nu hNu _ _ _ hDensity)=> z hz.
  exists (ed (eta z) y)%:E; split; rewrite real_total_integrand_graph.
  - reflexivity.
  - by rewrite /f hz.
have hMass r (hR : 0<r) (hSmallR : r<cap) :
    mu (@metric_closed_ball R UT (inc b) r)=nu (metric_closed_ball b r).
  rewrite hTrace /open_subtype_trace_measure /measure_image_pullback.
  by rewrite (hBallImage r hR hSmallR).
have hIntegral r (hR : 0<r) (hSmallR : r<cap) (J : R) :
    is_measure_subset_integral nu (metric_closed_ball b r) (real_total_integrand g) J%:E ->
    is_measure_subset_integral mu (@metric_closed_ball R UT (inc b) r) (real_total_integrand f) J%:E.
  move=> hJ.
  have hEqual := @zero_extension_almost_equal R WT (extended_real_line R) nu hNu
    0%E (metric_closed_ball b r) _ _ hAlmost.
  have hReplaced := measure_integral_almost_equal hNu hJ hEqual.
  have hTraced : is_measure_subset_integral tau (metric_closed_ball b r)
      (partial_function_precompose inc (real_total_integrand f)) J%:E.
    rewrite -hTrace.
    apply: (measure_integral_graph_equivalent _ hReplaced)=> z q.
    rewrite !partial_function_zero_extension_graph.
    by rewrite precompose_total_integrand_graph real_total_integrand_graph.
  have hPushed := (@open_trace_image_subset_integral_iff R XT W U hWU mu hMu
    hLocus (metric_closed_ball b r) (real_total_integrand f) J%:E).2 hTraced.
  by rewrite (hBallImage r hR hSmallR) in hPushed.
have hSmallIntegral := (@current_ball_scalar_integral_limit_iff R h2 n m
  W hW S hSmall b y l).1 hLimit.
apply: (@current_ball_scalar_integral_limit_iff R h2 n m U hU T hT (inc b) y l).2.
exact: (@ball_integral_quotient_image_locality R WT UT nu mu inc
  (real_total_integrand g) (real_total_integrand f) b l cap
  hCap hMass hIntegral hSmallIntegral).
Qed.

(** Source for [current_original_orientation_open_locality]:
    an actual graph value of the
    original normalized orientation on an
    open restriction is the same graph
    value for T. The maximal original
    partial domain is preserved, as required
    by 4.1.31, p. 390. *)
Theorem current_original_orientation_open_locality (b : WT) (v : E) :
  partial_function_graph (@CurrentOrientation.value R h2 n m W hW S hSmall) b v ->
  partial_function_graph (@CurrentOrientation.value R h2 n m U hU T hT) (inc b) v.
Proof.
move=> hGraph.
apply: ((@CurrentOrientation.laws R h2 n m U hU T hT).2 (inc b) v).2=> y.
apply: current_ball_scalar_open_locality.
exact: ((@CurrentOrientation.laws R h2 n m W hW S hSmall).2 b v).1 hGraph y.
Qed.
End OriginalOrientationOpenLocality.
