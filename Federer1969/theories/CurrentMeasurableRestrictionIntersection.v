(** Federer (1969), 4.1.32, p. 393: successive
    original measurable cuts retain the literal intersection.
    The original normalized restriction density agrees with
    the old density almost everywhere for the restricted
    variation, by the bounded-density uniqueness of 4.1.7.
    Proof and normalization witnesses remain arbitrary.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import DistributionIntegralFieldUP ExtendedRealOrderTopology
  Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AlternatingForms AlternatingPairing CurrentCoefficientNorms
  CurrentDomain CurrentSpaces CurrentEvaluation CurrentIntegrationCriterion
  CurrentMultivectorDual MultivectorDualSealed NormalisedCurrentSealed
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation
  BoundedCurrentDensityUniqueness OpenFamilyTopologyMathcomp
  SmoothTestEvaluation DistributionVariationDomain
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  CharacteristicFunctionUP CharacteristicFunctionSealed
  MeasureUP MeasureRestriction MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  MeasureDensityUP MeasureDensityTransfer RegularCharacteristicDensity
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  MeasurableFunctionUP MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  RestrictedIntegralIdentity RestrictedSubsetIntersectionIntegral
  PartialFunctionBasic PartialZeroExtension PartialExtendedOrderLoci
  SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CurrentMeasurableRestrictionIntersection.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation UT:=(current_domain R n U).
Local Notation C:=(@current_space R h2 n U hU m).
Local Notation DT:=(@current_test_space R h2 n U hU m).
Local Notation hE:=(@current_smooth_space_laws R h2 n U hU m).
Local Notation dvalues:=(@distribution_domain_values R
  (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)))
  U (A_m X R^o m) DT (smooth_test_values_hom hE)).
Local Notation VN:=(@current_vector_mass R h2 n m).
Local Notation hVN:=(@current_vector_mass_real_norm R h2 n m).
Variable T:C.
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 n m U hU T hT).
Local Notation eta:=(@NormalisedCurrent.auxiliary_density R h2 n m U hU T hT).
Local Notation hOriginal:=(@NormalisedCurrent.laws R h2 n m U hU T hT).
Local Notation hBase:=(normalised_distribution_representation_laws hOriginal).
Local Notation hm:=(distribution_representation_measure hBase).
Local Notation hr:=(distribution_representation_radon hBase).
Variable A:set UT.
Hypothesis hA:measure_measurable mu A.
Local Notation S:=(@current_measurable_restriction R h2 n m U hU T hT A hA).
Variable hS:@is_integration_representable_current R h2 n m U hU S.
Local Notation nu:=(@NormalisedCurrent.measure R h2 n m U hU S hS).
Local Notation zeta:=(@NormalisedCurrent.auxiliary_density R h2 n m U hU S hS).
Local Notation hSmall:=(@NormalisedCurrent.laws R h2 n m U hU S hS).
Local Notation hSmallBase:=(normalised_distribution_representation_laws hSmall).
Local Notation hn:=(distribution_representation_measure hSmallBase).
Local Notation hnr:=(distribution_representation_radon hSmallBase).

(** Source for [current_measurable_restriction_density_agreement]:
    the actual normalized density of the restricted current
    equals the old normalized density almost everywhere on
    its original restricted measure, by 4.1.7, p. 358.
    This supports repeated cell cuts in 4.1.32, p. 393,
    without choosing a new orientation representative. *)
Theorem current_measurable_restriction_density_agreement:
  measure_almost_everywhere nu [set x|zeta x=eta x].
Proof.
have hVariation:=@current_measurable_restriction_variation R h2 n m U hU
  T hT A hA hS.
pose chi:=@CharacteristicFunction.value R UT A.
have hChi:=@CharacteristicFunction.laws R UT A.
have hRegular:=borel_regular_is_regular hm (radon_borel_regular hm hr).
have hDensity:is_measure_density mu (real_total_integrand chi) nu.
  rewrite hVariation.
  exact:(@regular_characteristic_density R UT mu hm hRegular A chi hChi).
have hPositive:measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (real_total_integrand chi)).
  apply:(@measure_almost_everywhere_mono R UT mu hm setT _ _
    (measure_almost_everywhere_true hm))=>x _.
  exists (chi x)%:E;split;first by apply/real_total_integrand_graph.
  rewrite lee_fin;case:(pselect (A x))=>hx.
  - have hOne : chi x = 1 := @characteristic_on_set R UT A chi hChi x hx.
    by rewrite hOne ler01.
  - have hZero : chi x = 0 := @characteristic_off_set R UT A chi hChi x hx.
    by rewrite hZero lexx.
have hWeak:=@measure_density_measurable_function R UT
  (open_family_topological_space (@current_multivector_weak_laws R n m).1)
  mu nu hm (real_total_integrand chi)
  (partial_function_total (fun x:UT=>(eta x:open_family_topological_space
    (@current_multivector_weak_laws R n m).1))) hDensity hPositive
  (distribution_representation_weak_measurable hBase).
have hEtaAction:is_distribution_integral_action nu
    (@MultivectorDual.evaluation R X m) eta dvalues
    (@current_value R h2 n U hU m S).
  move=>phi.
  have hSubset:=@current_measurable_restriction_action R h2 n m U hU
    T hT A hA phi.
  have hRaw:=(@restricted_integral_zero_extension_iff R UT mu hm A
    (real_total_integrand (fun x:UT=>pairing (eta x)
      (@current_test_value R h2 n U hU m phi (set_val x))))
    (@current_value R h2 n U hU m S phi)%:E hA).2 hSubset.
  rewrite -hVariation in hRaw.
  change (is_measure_integral nu (real_total_integrand
    (fun x:UT=>@MultivectorDual.evaluation R X m (eta x)
      (@current_test_value R h2 n U hU m phi (set_val x))))
    (@current_value R h2 n U hU m S phi)%:E).
  have hPair : (fun x:UT=>@MultivectorDual.evaluation R X m (eta x)
      (@current_test_value R h2 n U hU m phi (set_val x))) =
      (fun x:UT=>pairing (eta x) (@current_test_value R h2 n U hU m phi (set_val x))).
    apply: funext=>x; exact (@MultivectorDual.laws R X m (eta x)
      (@current_test_value R h2 n U hU m phi (set_val x))).
  by rewrite hPair.
exact:(@bounded_current_density_almost_unique R h2 n m U hU nu hn hnr
  zeta eta (distribution_representation_weak_measurable hSmallBase) hWeak
  (normalised_distribution_density_unit_bound hSmall)
  (normalised_distribution_density_unit_bound hOriginal)
  (@current_value R h2 n U hU m S)
  (distribution_representation_action hSmallBase) hEtaAction).
Qed.

(** Source for [current_measurable_restriction_set_measurable]:
    every original variation-measurable set is measurable for
    the restricted variation, supporting repeated restrictions
    in 4.1.32, p. 393, by 2.1.2 and 4.1.7. *)
Theorem current_measurable_restriction_set_measurable (B:set UT):
  measure_measurable mu B->measure_measurable nu B.
Proof.
move=>hB;rewrite (@current_measurable_restriction_variation R h2 n m
  U hU T hT A hA hS).
exact (@measure_restrict_measurable R UT mu A B hB).
Qed.

(** Source for [current_measurable_restriction_intersection]:
    (T restricted A) restricted B is T restricted to
    A intersect B, the exact original intersection used
    by the finite affine cuts of 4.1.32, p. 393.
    Every original measurable-set and representation witness
    is permitted, and no global mass bound is added. *)
Theorem current_measurable_restriction_intersection (B:set UT)
    (hB:measure_measurable mu B) (hBS:measure_measurable nu B)
    (hAB:measure_measurable mu (A `&` B)):
  @current_measurable_restriction R h2 n m U hU S hS B hBS=
    @current_measurable_restriction R h2 n m U hU T hT (A `&` B) hAB.
Proof.
apply:(@current_values_extensional R h2 n m U hU)=>phi.
have hFirst:=@current_measurable_restriction_action R h2 n m U hU S hS B hBS phi.
have hSecond:=@current_measurable_restriction_action R h2 n m U hU T hT
  (A `&` B) hAB phi.
pose value:=@current_test_value R h2 n U hU m phi.
have hEqual:measure_almost_equal nu
    (real_total_integrand (fun x:UT=>pairing (zeta x) (value (set_val x))))
    (real_total_integrand (fun x:UT=>pairing (eta x) (value (set_val x)))).
  apply:(@measure_almost_everywhere_mono R UT nu hn _ _ _
    current_measurable_restriction_density_agreement)=>x hx.
  exists (pairing (eta x) (value (set_val x)))%:E.
  split;rewrite real_total_integrand_graph=>//;by rewrite hx.
have hEqualRestricted:=@zero_extension_almost_equal R UT (extended_real_line R)
  nu hn 0 B _ _ hEqual.
have hTransferred:=measure_integral_almost_equal hn hFirst hEqualRestricted.
rewrite (@current_measurable_restriction_variation R h2 n m U hU
  T hT A hA hS) in hTransferred.
have hIntersection:=(@restricted_subset_intersection_integral_iff R UT mu hm A B
  hA hB (real_total_integrand (fun x:UT=>pairing (eta x) (value (set_val x))))
  _).1 hTransferred.
exact:EFin_inj (measure_integral_unique hIntersection hSecond).
Qed.
End CurrentMeasurableRestrictionIntersection.
