(** Federer (1969), 4.2.26, p. 430. Recover the actual ambient
    variation from the modified Hausdorff density. *)
From mathcomp Require Import functions all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  NormMetric InnerNorm InnerMetric NormDifferentialUP ExteriorGrading
  HilbertFormCompactness RealNormUP CurrentSupportGeometry
  AlternatingPairing CurrentSpaces CurrentCoefficientNorms
  CurrentOpenAmbientVariationSealed CurrentIntegrationCriterion
  CurrentRectifiableSourceUP CurrentTotalDensityCarrierAction
  CurrentCarriedLoneTraceRepresentation CurrentCarriedAmbientDensityVariation
  AdmissibleDeformationRectifiableRestriction
  HausdorffMeasure RectifiableSetUP MeasureUP
  MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP
  MeasureAlmostBasic
  MeasureDensity MeasureDensityUP DensitySupportedRestriction
  MeasureLpMembershipUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP
  MeasurableRectifiableCarrierRadon EuclideanRadonNormPresentation
  RadonBorelRegularity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [nu_representative_carrier_variation]: the
    all-set variation formula of Federer 4.1.28, p. 385 applied to
    the modified density in Federer 4.2.26, p. 430. *)
Lemma nu_representative_carrier_variation (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (g : R_n R n -> exterior_power (R_n R n) m)
    (Q : @current_space R h2 n U hU m)
    (hQ : @is_integration_representable_current R h2 n m U hU Q) :
  let IT := inner_metric_space (@euclidean_inner_productP R n) in
  let H := @hausdorff_measure R IT m in
  let hNX := inner_norm_real_norm (@euclidean_inner_productP R n) in
  let hVN := @current_vector_mass_real_norm R h2 n m in
  measure_measurable H B -> @is_measure_m_rectifiable R IT H m B ->
  B `<=` U -> (forall x, ~ B x -> g x = 0) ->
  @compact (real_norm_metric_space hNX) (@current_support R h2 n U hU m Q) ->
  is_measure_lp_function H 1%R
    (partial_function_total (fun x => (g x : real_norm_metric_space hVN))) ->
  @is_current_rectifiable_source R h2 n m U hU g Q ->
  @CurrentOpenAmbientVariation.value R h2 n m U hU Q hQ =
    measure_with_density H
      (real_total_integrand (fun x => @current_vector_mass R h2 n m (g x))).
Proof.
move=> IT H hNX hVN hB hRect hBU hOff hCompact hLp hAction.
pose X := R_n R n.
pose VN := @current_vector_mass R h2 n m.
pose gamma := measure_restrict H B.
have hH := @hausdorff_measure_is_measure R IT m.
have hGamma := measure_restrict_is_measure hH B.
have hOffAE : measure_almost_everywhere H [set x | ~ B x -> g x = 0].
  exact: (measure_almost_everywhere_mono hH
    (fun x _ => hOff x) (measure_almost_everywhere_true hH)).
have [hGammaLp hGammaAction] :=
  @current_total_density_carrier_action R h2 n m H hH B hB g U hU Q
    hLp hOffAE hAction.
have hTest phi : is_measure_integral gamma (real_total_integrand
    (fun x => pairing (g x) (@current_test_value R h2 n U hU m phi x)))
    (@current_value R h2 n U hU m Q phi)%:E.
  apply: (measure_integral_graph_equivalent _ (hGammaAction phi)) => x z.
  rewrite real_total_integrand_graph; split.
  - by move=> [v [hv <-]]; change (g x = v) in hv; rewrite hv.
  - by move=> hz; exists (g x).
have hRadon := @measurable_rectifiable_carrier_radon R n m B hB hRect.
have hNormRadon := @euclidean_radon_norm_presentation R n gamma hGamma hRadon.
have hRegular := @radon_borel_regular R (real_norm_metric_space hNX)
  gamma hGamma hNormRadon.
have hFinite : (gamma setT < +oo)%E.
  by rewrite /gamma /measure_restrict setIT; exact hRect.2.
have hCarried : gamma (~` U) = 0%E.
  exact: (@measure_restrict_outside_null R X H hH B (~` U)
    (fun x hOutside hInside => hOutside (hBU x hInside))).
have hRep := @current_carried_lone_trace_representation R h2 n m U hU gamma
  hGamma hRegular hFinite hCarried g hGammaLp Q hTest.
rewrite (@current_carried_ambient_density_variation R h2 n m gamma hGamma
  g hGammaLp U hU hRegular hFinite hCarried Q hRep hQ hCompact).
apply: funext => A.
pose k := fun x => VN (g x).
pose rho := measure_with_density H (real_total_integrand k).
have hRho : is_measure_density H (real_total_integrand k) rho.
  exact: measure_with_density_laws.
have hSame : is_measure_density gamma (real_total_integrand k) rho.
  apply: (@supported_density_restricted_reference R X H rho hH _ B hRho hB)
    => x hx.
  apply/real_total_integrand_graph.
  have e : VN (0%R : exterior_power X m) = 0 := real_seminorm_zero hVN.1.
  by rewrite /k (hOff x hx) e.
exact: (measure_density_unique (measure_with_density_laws gamma _) hSame A).
Qed.
