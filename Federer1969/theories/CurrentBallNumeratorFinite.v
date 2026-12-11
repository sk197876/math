(** Federer (1969), 4.1.31, p. 390:
    every finite-measure original ball has
    the actual finite numerator used by
    the maximal orientation of 4.1.7,
    p. 357. Reuse the existing
    characteristic-field L1 integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import MetricSubsetBackground ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms
  CurrentDomain CurrentSpaces CurrentCoefficientNorms CurrentCoefficientCompleteness
  CurrentMultivectorDual MultivectorDualSealed CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentOriginalBallFormula CurrentBallLimitsUP
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  DualLoneIntegralUP DualLoneIntegralSealed MeasureVectorIntegralUP
  MeasureVectorCharacteristicIntegral AbstractDualCharacteristicPairing
  MeasureUP RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  MetricClosedBalls CharacteristicFunctionUP CharacteristicFunctionSealed
  PartialFunctionBasic SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentBallNumerator.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (A_m X R^o m).
Local Notation V := (exterior_power X m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (@current_form_comass R h2 n m).
Local Notation hNY := (@current_form_comass_real_norm R h2 n m).
Local Notation VN := (@current_vector_mass R h2 n m).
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
Local Notation I := (@current_representation_lone_integral R h2 n m U hU T mu xi hNormal).

(** Source for [current_ball_finite_scalar_integral]:
    the actual L1 extension evaluates
    a characteristic ball times every
    covector, as in 4.1.7, p. 357.
    Only the literal ball's finite mass
    is needed for this numerator. *)
Theorem current_ball_finite_scalar_integral
    (b : UT) (r mass : R) (y : Y) :
  mu (metric_closed_ball b r) = mass%:E ->
  exists J : R, is_measure_subset_integral mu (metric_closed_ball b r)
    (real_total_integrand (fun z : UT => ed (xi z) y)) J%:E.
Proof.
move=> hMass.
pose B := metric_closed_ball b r.
have hMeas := @borel_regular_borel_measurable R UT mu hm
  (radon_borel_regular hm hr) B
  (closed_borel_set (@metric_closed_ball_closed R UT b r)).
pose chi := @CharacteristicFunction.value R UT B.
have hChi := @CharacteristicFunction.laws R UT B.
have hCharacteristic := @measure_vector_characteristic_integral R UT Y NY hNY
  mu hm B chi mass y hChi hMeas hMass.
have hI := @DualLoneIntegral.laws R UT Y NY hNY (@current_form_separable R h2 n m)
  V ed VN (@current_multivector_continuous_dual R h2 n m)
  (@current_multivector_weak_opens R n m) (@current_multivector_weak_laws R n m)
  mu hm xi (distribution_representation_weak_measurable hBase)
  (normalised_distribution_density_unit_bound hNormal).
pose F := @current_ball_characteristic_field R h2 n m U y b r.
have hAction := @hI F hCharacteristic.1.
exists (I F).
exact: (measure_integral_graph_equivalent
  (@abstract_dual_characteristic_pairing_graph R UT Y V ed xi B chi hChi y)
  hAction).
Qed.
End CurrentBallNumerator.
