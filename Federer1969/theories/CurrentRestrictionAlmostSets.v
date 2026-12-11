(** Federer (1969), 4.1.32, p. 393: two restricting
    loci which agree almost everywhere for the actual original
    variation give the same current restriction. This supporting
    step permits the null time-zero exception in the printed
    cone argument. The original measurable restriction of 4.1.7,
    p. 356, is retained.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentDomain CurrentSpaces
  CurrentEvaluation CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentMeasurableRestriction CharacteristicFunctionUP CharacteristicFunctionSealed
  RealSubsetCharacteristicIntegral DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentRestrictionAlmostSets.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation UT:=(current_domain R n U).
Variable T:@current_space R h2 n U hU m.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation eta:=(@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation hm:=(distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m U hU T hT))).
Variables A B:set UT.
Hypothesis hA:measure_measurable mu A.
Hypothesis hB:measure_measurable mu B.

(** Source for [current_measurable_restriction_almost_sets]: the
    null-modification rule of 2.4.3 applied to the original current
    restriction, supporting the two invariant cone sides in Federer
    4.1.32, p. 393. No global mass assumption is needed. *)
Theorem current_measurable_restriction_almost_sets:
  measure_almost_everywhere mu [set x|A x<->B x]->
  @current_measurable_restriction R h2 n m U hU T hT A hA=
    @current_measurable_restriction R h2 n m U hU T hT B hB.
Proof.
move=>hAgree;apply:(@current_values_extensional R h2 n m U hU)=>phi.
pose F x:=pairing (eta x)
  (@current_test_value R h2 n U hU m phi (set_val x)).
pose chiA:=@CharacteristicFunction.value R UT A.
pose chiB:=@CharacteristicFunction.value R UT B.
have hIntegralA:=(@real_subset_characteristic_integral R UT mu A chiA F
  (@current_value R h2 n U hU m
    (@current_measurable_restriction R h2 n m U hU T hT A hA) phi)%:E
  (@CharacteristicFunction.laws R UT A)).1
  (@current_measurable_restriction_action R h2 n m U hU T hT A hA phi).
have hIntegralB:=(@real_subset_characteristic_integral R UT mu B chiB F
  (@current_value R h2 n U hU m
    (@current_measurable_restriction R h2 n m U hU T hT B hB) phi)%:E
  (@CharacteristicFunction.laws R UT B)).1
  (@current_measurable_restriction_action R h2 n m U hU T hT B hB phi).
have hEqual:measure_almost_equal mu
    (real_total_integrand (fun x=>chiA x*F x))
    (real_total_integrand (fun x=>chiB x*F x)).
  apply:(@measure_almost_everywhere_mono R UT mu hm _ _ _ hAgree)=>x hx.
  have hValue:chiA x=chiB x.
    rewrite /chiA /chiB.
    case:(pselect (A x))=>hInside.
    - transitivity (1:R).
      + exact (@characteristic_on_set R UT A chiA (@CharacteristicFunction.laws R UT A) x hInside).
      + symmetry; exact (@characteristic_on_set R UT B chiB (@CharacteristicFunction.laws R UT B) x (hx.1 hInside)).
    - transitivity (0:R).
      + exact (@characteristic_off_set R UT A chiA (@CharacteristicFunction.laws R UT A) x hInside).
      + symmetry; exact (@characteristic_off_set R UT B chiB (@CharacteristicFunction.laws R UT B) x
          (fun hxB => hInside (hx.2 hxB))).
  exists (chiB x*F x)%:E;split;rewrite real_total_integrand_graph=>//.
  by rewrite hValue.
exact:EFin_inj (measure_integral_unique
  (measure_integral_almost_equal hm hIntegralA hEqual) hIntegralB).
Qed.
End CurrentRestrictionAlmostSets.
