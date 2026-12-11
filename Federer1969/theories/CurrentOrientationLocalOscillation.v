(** Federer (1969), 4.1.31, p. 390:
    local scalar continuity bounds determine
    a genuine value of the ACTUAL
    maximal partial orienting field.
    No conull replacement domain is used. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MetricSubsetBackground MeasureSubsetIntegral
  Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMultivectorDual
  MultivectorDualSealed DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentBallLimitsUP CurrentOrientationSealed
  CurrentBallScalarIntegralLimit CurrentBallNumeratorFinite BallIntegralLocalOscillation
  MeasureUP MeasureAlmostUP RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  TopologicalBorel MetricClosedBalls PartialFunctionUP SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentLocalOscillation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (A_m X R^o m).
Local Notation V := (exterior_power X m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation ed := (@MultivectorDual.evaluation R X m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (metric_subset (U : set (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))))).
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation hNormal := (@NormalisedCurrent.laws R h2 n m U hU T hT).
Local Notation hBase := (normalised_distribution_representation_laws hNormal).
Local Notation hm := (distribution_representation_measure hBase).
Local Notation hr := (distribution_representation_radon hBase).

(** Source for [current_orientation_from_local_oscillation]:
    apply the original all-covector ball
    definition, 4.1.7, p. 357,
    to the local continuous orientation
    in 4.1.31, p. 390.
    Positive finite ball masses and all
    numerator memberships are derived before
    the original quotient limit is used. *)
Theorem current_orientation_from_local_oscillation
    (b : UT) (v : V) (cap : R) :
  0 < cap ->
  (forall r : R, 0 < r -> r < cap ->
    exists mass : R, mu (metric_closed_ball b r) = mass%:E /\ 0 < mass) ->
  (forall (y : Y) (e : R), 0 < e -> exists d : R, 0 < d /\
    forall r : R, 0 < r -> r < d ->
      measure_almost_everywhere_on mu (metric_closed_ball b r)
        [set z | ed v y - e <= ed (xi z) y <= ed v y + e]) ->
  partial_function_graph (@CurrentOrientation.value R h2 n m U hU T hT) b v.
Proof.
move=> hCap hFinite hOscillation.
apply: ((@CurrentOrientation.laws R h2 n m U hU T hT).2 b v).2=> y.
apply: (@current_ball_scalar_integral_limit_iff R h2 n m U hU T hT b y (ed v y)).2.
have hNumerator r (hR : 0 < r) (hSmall : r < cap) :
    measure_measurable mu (metric_closed_ball b r) /\
    exists J mass : R, mu (metric_closed_ball b r) = mass%:E /\
      0 < mass /\ is_measure_subset_integral mu (metric_closed_ball b r)
        (real_total_integrand (fun z : UT => ed (xi z) y)) J%:E.
  have [mass [hMass hPositive]] := hFinite r hR hSmall.
  have [J hJ] := @current_ball_finite_scalar_integral R h2 n m U hU T hT b r mass y hMass.
  split.
  - exact: (@borel_regular_borel_measurable R UT mu hm (radon_borel_regular hm hr)
      (metric_closed_ball b r) (closed_borel_set (@metric_closed_ball_closed R UT b r))).
  - exists J, mass; by split=> //; split.
exact: (@ball_integral_limit_from_local_oscillation R UT mu hm
  (fun z : UT => ed (xi z) y) b (ed v y) cap hCap hNumerator (hOscillation y)).
Qed.
End CurrentLocalOscillation.
