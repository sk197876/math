(** Federer (1969), 4.1.28(4)–(5), p. 385:
    the original partial Hausdorff-summable density
    represents the same current on U, and
    its mass weights the actual original
    variation. This supporting step precedes the
    density-one and tangent comparisons of 3.2.19,
    p. 256. It uses no integer or
    simplicity hypothesis before one is needed. *)
From mathcomp Require Import functions all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms AlternatingPairing CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed OpenCurrentDensityUP
  CurrentRepresentedDensityVariation MeasureUP MeasureRestriction MeasureRestrictionSupport
  MeasureDensity MeasureLpMembershipUP MeasureIntegralUP RadonMeasureUP RadonBorelRegularity
  HausdorffMeasure RectifiableSetUP OpenSubspaceMeasure SubspaceBorelRegularMeasure
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP
  PartialFunctionSourcePostcomposition SummableRealFunctionUP ExtendedRealOrderTopology
  MeasurableRectifiableCarrierRadon EuclideanRadonNormPresentation
  RectifiableTangentCarrierTraceRadon CurrentPartialDensityTotalRepresentative
  CurrentCarriedLoneTraceRepresentation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section CarrierDensityVariation.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation ev := (@current_test_value R h2 n U hU m).
Local Notation action := (@current_value R h2 n U hU m).
Variable B : set X.
Hypothesis hB : measure_measurable H B.
Hypothesis hRect : @is_measure_m_rectifiable R IT H m B.
Hypothesis hBU : B `<=` U.
Local Notation gamma := (measure_restrict H B).
Local Notation tau := (@open_subspace_measure R XT U gamma).
Variable eta : partial_function X (real_norm_metric_space hVN).
Variable T : C.

(** Source for [rectifiable_carrier_partial_density_variation]:
    the Radon representation and mass-density formula
    used in (4) to (5) of
    4.1.28, p. 385, by 4.1.7,
    pp. 357–358. Every original partial
    density value and every test action is
    retained. The final integer density and
    tangent conclusions require the subsequent argument. *)
Theorem rectifiable_carrier_partial_density_variation :
  is_measure_lp_function gamma 1%R eta ->
  (forall phi : DT, is_measure_integral gamma
    (partial_function_source_postcompose eta
      (fun x v => ((pairing v (ev phi x))%:E : extended_real_line R)))
    (action T phi)%:E) ->
  exists g : X -> real_norm_metric_space hVN,
    is_partial_function_total_extension eta g /\
    is_measure_lp_function gamma 1%R (partial_function_total g) /\
    @is_locally_integrable_open_current_density R h2 n m U tau
      (fun x : UT => g (set_val x)) /\
    @is_current_integration_representation R h2 n m U hU T tau
      (fun x : UT => g (set_val x)) /\
    forall hT : @is_integration_representable_current R h2 n m U hU T,
      @NormalisedCurrent.measure R h2 n m U hU T hT =
      measure_with_density tau
        (real_total_integrand (fun x : UT => VN (g (set_val x)))).
Proof.
move=> hLp hAction.
have hH := @hausdorff_measure_is_measure R IT m.
have hGamma := measure_restrict_is_measure hH B.
have hRadon := @measurable_rectifiable_carrier_radon R n m B hB hRect.
have hNormRadon := @euclidean_radon_norm_presentation R n gamma hGamma hRadon.
have hRegular := @radon_borel_regular R XT gamma hGamma hNormRadon.
have hFinite : (gamma setT < +oo)%E.
  by rewrite /measure_restrict setIT; exact: hRect.2.
have hCarried : gamma (~` U) = 0%E.
  exact (@measure_restrict_outside_null R _ _ hH B (~` U)
    (fun x hOutside hInside => hOutside (@hBU x hInside))).
have [g [hExtension [hGLp hGAction]]] :=
  @current_partial_density_total_representative R h2 n m U hU gamma hGamma eta T
    hLp hAction.
have hField := @current_carried_lone_trace_field R h2 n m U hU gamma
  hGamma hRegular hFinite hCarried g hGLp.
have hRep := @current_carried_lone_trace_representation R h2 n m U hU gamma
  hGamma hRegular hFinite hCarried g hGLp T hGAction.
have hTau : is_measure tau := @subspace_image_measure_laws R XT U gamma hGamma.
have hTauRadon := @rectifiable_tangent_carrier_trace_radon R n m U hU B hB hRect.
exists g; split; first exact: hExtension.
split; first exact: hGLp.
split; first exact: hField.
split; first exact: hRep.
move=> hT.
exact: (@current_represented_original_variation R h2 n m U hU tau hTau hTauRadon
  (fun x : UT => g (set_val x)) hField T hRep hT).
Qed.
End CarrierDensityVariation.
