(** Federer (1969), 4.1.7, p. 357,
    used in the postscript of 4.1.31,
    p. 390: the original scalar quotient
    uses the actual L1 extension. Its
    limit is exactly the scalar subset-integral
    mean limit, retaining positive finite masses
    and actual characteristic-field membership. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric
  MetricSubsetBackground NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading AlternatingForms
  CurrentDomain CurrentSpaces CurrentCoefficientNorms CurrentCoefficientCompleteness
  CurrentMultivectorDual MultivectorDualSealed CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentOriginalBallFormula CurrentBallLimitsUP
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  OpenFamilyTopologyMathcomp DualLoneIntegralUP DualLoneIntegralSealed
  AbstractDualCharacteristicPairing LoneCharacteristicBallQuotient
  BallIntegralQuotientLimitUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence MetricClosedBalls CharacteristicFunctionSealed
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarIntegralLimit.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (A_m X R^o m).
Local Notation E := (exterior_power X m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (@current_form_comass R h2 n m).
Local Notation hNY := (@current_form_comass_real_norm R h2 n m).
Local Notation DN := (@current_vector_mass R h2 n m).
Local Notation ed := (@MultivectorDual.evaluation R X m).
Local Notation hDual := (@current_multivector_continuous_dual R h2 n m).
Local Notation O := (@current_multivector_weak_opens R n m).
Local Notation hO := (@current_multivector_weak_laws R n m).
Variable U : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Local Notation UT := (metric_subset
  (U : set (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))))).
Variable T : @current_space R h2 n U hU m.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation hNormal := (@NormalisedCurrent.laws R h2 n m U hU T hT).
Local Notation hBase := (normalised_distribution_representation_laws hNormal).
Local Notation hm := (distribution_representation_measure hBase).
Local Notation hr := (distribution_representation_radon hBase).
Local Notation I := (@current_representation_lone_integral R h2 n m U hU
  T mu xi hNormal).

(** Source for [current_ball_scalar_integral_limit_iff]:
    the literal original quotient limit and
    its scalar integral version agree,
    by 4.1.5, p. 350, in
    4.1.7, p. 357. This supports
    the all-point local orientation in
    4.1.31, p. 390. *)
Theorem current_ball_scalar_integral_limit_iff (x : UT) (y : Y) (l : R) :
  @is_current_ball_scalar_limit R h2 n m U hU T hT y x l <->
  @is_ball_integral_quotient_limit R UT mu
    (real_total_integrand (fun z : UT=>ed (xi z) y)) x l.
Proof.
have hI := @DualLoneIntegral.laws R UT Y NY hNY (@current_form_separable R h2 n m)
  E ed DN hDual O hO mu hm xi (distribution_representation_weak_measurable hBase)
  (normalised_distribution_density_unit_bound hNormal).
split=> hLimit epsilon hEpsilon.
- have [d [hD hClose]] := hLimit epsilon hEpsilon.
  exists d; split; first exact hD.
  move=> r hR hSmall.
  have [q [[hRadius [mass [hMass [hMassPositive [hMember hQuotient]]]]] hError]] :=
    hClose r hR hSmall.
  pose F := @current_ball_characteristic_field R h2 n m U y x r.
  have hAction := @hI F hMember.
  have hSubset := measure_integral_graph_equivalent
    (@abstract_dual_characteristic_pairing_graph R UT Y E ed xi
      (metric_closed_ball x r)
      (@CharacteristicFunction.value R UT (metric_closed_ball x r))
      (@CharacteristicFunction.laws R UT (metric_closed_ball x r)) y) hAction.
  exists (I F),mass; split; first exact hMass.
  split; first exact hMassPositive.
  split; first exact hSubset.
  by rewrite hQuotient in hError.
- have hNumerator := @lone_characteristic_ball_quotient R UT Y NY hNY E ed xi
    mu hm hr I hI x y l hLimit.
  have [d [hD hClose]] := hNumerator epsilon hEpsilon.
  exists d; split; first exact hD.
  move=> r hR hSmall.
  have [mass [hMass [hMassPositive [hMember hError]]]] := hClose r hR hSmall.
  exists (I (@current_ball_characteristic_field R h2 n m U y x r)/mass).
  split; last exact hError.
  split; first exact hR.
  exists mass; split; first exact hMass.
  split; first exact hMassPositive.
  split; [exact hMember|reflexivity].
Qed.
End ScalarIntegralLimit.
