(** Federer (1969), 4.1.28, p. 386. In the unit-density case,
    the mass lost by restricting to a chart image is the original
    variation of its complement. The action of the two restrictions
    adds to the original action on every test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentDomain CurrentSpaces
  CurrentEvaluation CurrentCoefficientNorms CurrentIntegrationCriterion
  MultivectorDualSealed NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation CurrentMassSealed
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureUP MeasureFiniteClosure
  MeasureIntegralUP MeasureIntegralUniqueness RealSubsetCharacteristicIntegral
  SummableRealArithmetic SummableRealFunctionUP Bilinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RestrictionResidual.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation Cur := (@current_space R h2 n U hU m).
Local Notation act := (@current_value R h2 n U hU m).
Local Notation ev := (@current_test_value R h2 n U hU m).
Variable T : Cur.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation eta := (@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Variable A : set UT.
Hypothesis hA : measure_measurable mu A.
Let hAc := measure_measurable_complement hA.
Local Notation TA := (@current_measurable_restriction R h2 n m U hU T hT A hA).
Local Notation TAc := (@current_measurable_restriction R h2 n m U hU T hT (~` A) hAc).

(** Source for [current_restriction_residual_complement]: the
    complementary currents in the mass display of 4.1.28, p. 386.
    This identity holds for each variation-measurable chart image. *)
Theorem current_restriction_residual_complement :
  T - TA = TAc.
Proof.
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
have hAdd : TAc + TA = T.
  apply: (@current_values_extensional R h2 n m U hU) => phi.
  pose k := fun x : UT => pairing (eta x) (ev phi (set_val x)).
  pose s := @CharacteristicFunction.value R UT A.
  pose t := @CharacteristicFunction.value R UT (~` A).
  have hs := @CharacteristicFunction.laws R UT A.
  have ht := @CharacteristicFunction.laws R UT (~` A).
  pose a := act (TA) phi.
  pose b := act (TAc) phi.
  have hIA := (@real_subset_characteristic_integral R UT mu A s k a%:E hs).1
    (@current_measurable_restriction_action R h2 n m U hU T hT A hA phi).
  have hIB := (@real_subset_characteristic_integral R UT mu (~` A) t k b%:E ht).1
    (@current_measurable_restriction_action R h2 n m U hU T hT (~` A) hAc phi).
  have hSum := @real_total_integral_add R UT mu (distribution_representation_measure hBase)
    (fun x => t x * k x) (fun x => s x * k x) b a hIB hIA.
  have hPoint : (fun x => t x * k x + s x * k x) = k.
    apply: funext => x; case: (pselect (A x)) => hx.
    - by rewrite /t /s (characteristic_off_set ht (fun h => h hx))
        (characteristic_on_set hs hx) mul0r mul1r add0r.
    - by rewrite /t /s (characteristic_on_set ht hx)
        (characteristic_off_set hs hx) mul1r mul0r addr0.
  rewrite hPoint in hSum.
  have hOriginal := distribution_representation_action hBase phi.
  change (is_measure_integral mu (real_total_integrand
    (fun x : UT => @MultivectorDual.evaluation R X m (eta x) (ev phi (set_val x))))
    (act T phi)%:E) in hOriginal.
  have hPair : (fun x : UT =>
    @MultivectorDual.evaluation R X m (eta x) (ev phi (set_val x))) = k.
    apply: funext => x; by rewrite MultivectorDual.laws.
  rewrite hPair in hOriginal.
  rewrite (linD (hom_linear act)) hom_addE.
  exact: EFin_inj (measure_integral_unique hSum hOriginal).
have hCancel := congr1 (fun S : Cur => S - TA) hAdd.
change (TAc + TA - TA = T - TA) in hCancel.
by rewrite addrK in hCancel; exact: esym hCancel.
Qed.

(** Source for [current_chart_restriction_residual_mass]: the
    exact mass on the complement of the chart in 4.1.28, p. 386,
    before identifying the unit-density variation with Hausdorff measure. *)
Theorem current_chart_restriction_residual_mass :
  @CurrentMass.value R h2 n m U hU (T - TA) = mu (~` A).
Proof.
rewrite current_restriction_residual_complement.
exact: (@current_measurable_restriction_mass R h2 n m U hU T hT (~` A) hAc).
Qed.
End RestrictionResidual.
