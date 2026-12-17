(** Federer (1969), 4.3.11, p. 449: the pointwise orientation
    in the weighted formula is unchanged by open restriction.
    Compare the actual positive-radius ball integrals in
    4.1.7, p. 357, and 4.1.5, p. 350. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import MetricSubsetBackground ExtendedRealOrderTopology
  ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms
  CurrentCoefficientNorms CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  CurrentMultivectorDual MultivectorDualSealed NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CurrentOpenRestriction CurrentOpenRestrictionVariation CurrentBallLimitsUP
  CurrentOrientationSealed CurrentLocalOpenTraceRepresentation CurrentLocalOpenTraceDensity
  CurrentOpenTraceIntegral CurrentOpenTraceBallGeometry CurrentBallScalarIntegralLimit BallIntegralQuotientLimitUP
  CurrentOriginalOrientationOpenLocality OpenSubtypeTraceMeasure MeasureImagePullback
  PartialFunctionUP PartialFunctionPrecomposition PartialZeroExtension
  MeasureDensityTransfer MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence SummableRealFunctionUP CovariantMeasureImage MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenOrientation.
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

(** Source for [orientation_ball_restriction]: supporting step for the
    orientation in Federer 4.3.11, p. 449, restricted to an open ball using
    the current representation in 4.1.7, pp. 355–358. *)
Local Lemma orientation_ball_restriction (b : WT) (y : Y) (l : R) :
  @is_current_ball_scalar_limit R h2 n m U hU T hT y (inc b) l ->
  @is_current_ball_scalar_limit R h2 n m W hW S hSmall y b l.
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
have hAlmost : measure_almost_equal nu (real_total_integrand (fun z : WT=>f (inc z)))
    (real_total_integrand g).
  apply: (@measure_almost_everywhere_mono R WT nu hNu _ _ _ hDensity)=> z hz.
  exists (ed (eta z) y)%:E; split; rewrite real_total_integrand_graph //.
  by rewrite /f hz.
have hLarge := (@current_ball_scalar_integral_limit_iff R h2 n m U hU T hT (inc b) y l).1 hLimit.
apply: (@current_ball_scalar_integral_limit_iff R h2 n m W hW S hSmall b y l).2.
move=> eps he.
have [d [hd hD]] := hLarge eps he.
exists (Num.min d cap); split; first by rewrite lt_min hd hCap.
move=> r hr; rewrite lt_min=> /andP [hrD hrC].
have [J [mass [hM [hPos [hInt hE]]]]] := @hD r hr hrD.
exists J,mass; split.
- by rewrite hTrace /open_subtype_trace_measure /measure_image_pullback (hBallImage r hr hrC).
split; first exact: hPos.
split; last exact: hE.
have hIn : is_measure_subset_integral tau (metric_closed_ball b r)
    (partial_function_precompose inc (real_total_integrand f)) J%:E.
  apply: (@open_trace_image_subset_integral_iff R XT W U hWU mu hMu
    hLocus (metric_closed_ball b r) (real_total_integrand f) J%:E).1.
  by rewrite (hBallImage r hr hrC).
have hI : is_measure_subset_integral nu (metric_closed_ball b r)
    (real_total_integrand (fun z : WT=>f (inc z))) J%:E.
  rewrite hTrace.
  apply: (measure_integral_graph_equivalent _ hIn)=> z q.
  by rewrite !partial_function_zero_extension_graph precompose_total_integrand_graph.
apply: (@measure_integral_almost_equal R WT nu hNu _ _ J%:E hI).
exact: (@zero_extension_almost_equal R WT (extended_real_line R) nu hNu
  0%E (metric_closed_ball b r) _ _ hAlmost).
Qed.

(** Source for [slice_transverse_orientation_open_iff]:
    the exact orientation graph at an interior point of
    Federer 4.3.11, p. 449, before and after extending the
    source current from its open domain. *)
Theorem slice_transverse_orientation_open_iff (b:WT) v :
  partial_function_graph (@CurrentOrientation.value R h2 n m W hW S hSmall) b v <->
  partial_function_graph (@CurrentOrientation.value R h2 n m U hU T hT) (inc b) v.
Proof.
split; first exact: (@current_original_orientation_open_locality R h2 n m W U hW hU hWU T hT hSmall b v).
move=> hGraph.
apply: ((@CurrentOrientation.laws R h2 n m W hW S hSmall).2 b v).2=> y.
apply: orientation_ball_restriction.
exact: ((@CurrentOrientation.laws R h2 n m U hU T hT).2 (inc b) v).1 hGraph y.
Qed.
End OpenOrientation.
