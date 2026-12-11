(** Federer (1969), 4.1.28, p. 386:
    each original integer tangent-density carrier
    has Hausdorff measure at most the
    mass of its current. Its actual
    density, extended by zero, has L1
    norm exactly that original mass. These
    are the finite-carrier and summable-series
    inputs used before taking the union. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm AssociatedSubspace AlternatingForms AlternatingPairing
  PairingLinear CurrentDomain CurrentSpaces CurrentCoefficientNorms CurrentSimpleVectorEuclideanNorm
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  RectifiableCurrentCharacterisationUP RectifiableCarrierPartialDensityVariation
  RectifiableTangentDensityFiniteMass MeasurableRectifiableCarrierRadon
  EuclideanRadonNormPresentation CurrentCarriedLoneTraceMass CurrentCarrierTotalField
  HausdorffMeasure RectifiableSetUP MeasureUP MeasureRestriction MeasureRestrictionSupport
  MeasureAlmostUP MeasureAlmostBasic MeasureLpMembershipUP MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral MeasureDensity
  FinitePositiveDensityLower SummableRealFunctionUP PartialFunctionUP
  PartialFunctionBasic PartialFunctionExtensionUP PartialFunctionSourcePostcomposition MeasurableFunctionUP
  PartialZeroExtensionLaws MeasureApproximateTangentUP RadonMeasureUP RadonBorelRegularity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section IntegerMassData.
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
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior
  (inner_norm (@euclidean_inner_productP R n)) U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation DT := (@current_test_space R h2 n U hU m).
Local Notation ev := (@current_test_value R h2 n U hU m).
Local Notation action := (@current_value R h2 n U hU m).
Local Notation M := (@CurrentMass.value R h2 n m U hU).

(** Source for [integer_tangent_density_mass_data]: the
    original η_j, B_j and exact norm
    integral in the implication (3) to
    (4) of 4.1.28, p. 386.
    No compactness of the individual current
    or of all carriers together is
    imposed; the original U trace gives
    the exact mass identity. *)
Theorem integer_tangent_density_mass_data (T : C) :
  @is_integer_tangent_density_current R h2 n m U hU T ->
  exists B : set X, exists f : X -> V,
    measure_measurable H B /\
    @is_measure_m_rectifiable R IT H m B /\
    B `<=` (@current_support R h2 n U hU m T) /\
    (forall x, ~B x -> f x = 0) /\
    is_measure_lp_function H 1%R
      (partial_function_total (fun x => (f x : real_norm_metric_space hVN))) /\
    is_measure_integral H (real_total_integrand (fun x => VN (f x))) (M T) /\
    (H B <= M T)%E /\
    (forall phi : DT, is_measure_integral H
      (real_total_integrand (fun x => pairing (f x) (ev phi x))) (action T phi)%:E) /\
    measure_almost_everywhere_on H B [set x | exists q : nat,
      simple (f x) /\ (0<q)%N /\ EN (f x)=q%:R /\
      measure_approximate_tangent_cone hNX (measure_restrict H B) m x =
        [set z | FedererSimple.T (f x) z]].
Proof.
move=> [B [hB [hRect [hSupport [eta [hLp [hAction hInteger]]]]]]].
have hH := @hausdorff_measure_is_measure R IT m.
pose gamma := measure_restrict H B.
have hGamma : is_measure gamma := measure_restrict_is_measure hH B.
have hBU : B `<=` U by move=> x hx; exact: (hSupport x hx).1.
have hRadon := @measurable_rectifiable_carrier_radon R n m B hB hRect.
have hNormRadon := @euclidean_radon_norm_presentation R n gamma hGamma hRadon.
have hRegular := @radon_borel_regular R XT gamma hGamma hNormRadon.
have hFinite : (gamma setT < +oo)%E.
  by rewrite /gamma /measure_restrict setIT; exact: hRect.2.
have hCarried : gamma (~` U) = 0%E.
  exact (@measure_restrict_outside_null R _ _ hH B (~` U)
    (fun x hOutside hInside => hOutside (@hBU x hInside))).
have [g [hExtension [hGLp [hField [hRep hVariation]]]]] :=
  @rectifiable_carrier_partial_density_variation R h2 n m U hU B hB hRect hBU
    eta T hLp hAction.
have hNorm := @current_carried_lone_trace_mass R h2 n m U hU gamma hGamma
  hRegular hFinite hCarried g hGLp T hRep.
have [f [hFOn [hFOff [hFLp hTransport]]]] :=
  @current_carrier_total_field R h2 n m H hH B hB g hGLp.
have hZeroNorm (x : X) : VN (0 : V) = 0 := real_seminorm_zero hVN.1.
have hFullNorm := (hTransport (fun _ v => VN v) hZeroNorm (M T)).1 hNorm.
pose P := [set x | exists v : V, exists q : nat,
  partial_function_graph eta x v /\ simple v /\ (0<q)%N /\ EN v=q%:R /\
  measure_approximate_tangent_cone hNX gamma m x = [set z | FedererSimple.T v z]].
have hIntegerGamma : measure_almost_everywhere gamma P.
  change (H (B `\` P) = 0%E); exact: hInteger.
have hGeometry : measure_almost_everywhere gamma [set x | exists q : nat,
    simple (g x) /\ (0<q)%N /\ EN (g x)=q%:R /\
    measure_approximate_tangent_cone hNX gamma m x = [set z | FedererSimple.T (g x) z]].
  apply: (measure_almost_everywhere_mono hGamma _ hIntegerGamma)
    => x [v [q [hValue [hSimple [hQ [hEN hTangent]]]]]].
  have hG := hExtension x v hValue.
  exists q; by rewrite hG.
have hLower : measure_almost_everywhere gamma [set x | 1 <= 1*VN (g x)].
  apply: (measure_almost_everywhere_mono hGamma _ hGeometry)
    => x [q [hSimple [hQ [hEN _]]]].
  change (is_true (1 <= 1*VN (g x))).
  rewrite mul1r (@current_simple_vector_euclidean_norm R h2 n m (g x)
    (fun _ => hSimple)) hEN ler1n.
  exact: hQ.
pose nu := measure_with_density gamma (real_total_integrand (fun x => VN (g x))).
have hNuTotal : nu setT = M T.
  rewrite /nu (measure_with_density_laws gamma _ setT).
  have hWhole : is_measure_subset_integral gamma setT
      (real_total_integrand (fun x => VN (g x))) (M T).
    apply: (measure_integral_graph_equivalent _ hNorm) => x a.
    exact: iff_sym (partial_zero_extension_whole_graph _ _ x a).
  exact: measure_upper_integral_unique (measure_upper_integral_specification _ _) hWhole.2.1.
have hMassBound := @finite_positive_density_lower R X gamma nu hGamma
  (fun x => VN (g x)) (measure_with_density_laws gamma _)
  (fun x => real_seminorm_nonnegative hVN.1 (g x)) 1 (ltr01) hLower setT.
have hCarrierBound : (H B <= M T)%E.
  by rewrite mul1e hNuTotal /gamma /measure_restrict setIT in hMassBound.
have hGAction (phi : DT) : is_measure_integral gamma
    (real_total_integrand (fun x => pairing (g x) (ev phi x))) (action T phi)%:E.
  apply: (@measure_integral_almost_equal R X gamma hGamma _ _ _ (hAction phi)).
  apply: (@measure_almost_everywhere_mono R X gamma hGamma _ _ _
    (measurable_function_domain hLp.2.1.1)) => x [v hV].
  exists (pairing v (ev phi x))%:E; split.
  - exists v; by split.
  - by rewrite real_total_integrand_graph (@hExtension x v hV).
have hFullAction (phi : DT) : is_measure_integral H
    (real_total_integrand (fun x => pairing (f x) (ev phi x))) (action T phi)%:E.
  have hZero (x : X) : pairing (0 : V) (ev phi x) = 0.
    by rewrite -pairing_leftE linear0.
  exact: (hTransport (fun x v => pairing v (ev phi x)) hZero _).1 (hGAction phi).
have hInside : measure_almost_everywhere gamma B.
  exact: (measure_restrict_outside_null hH (fun x hx => hx)).
pose Gf : set X := [set x | exists q : nat,
    simple (f x) /\ (0<q)%N /\ EN (f x)=q%:R /\
    measure_approximate_tangent_cone hNX gamma m x = [set z | FedererSimple.T (f x) z]].
have hFinalGeometry : measure_almost_everywhere_on H B Gf.
  change (measure_almost_everywhere gamma Gf).
  apply: (measure_almost_everywhere_mono hGamma _
    (measure_almost_everywhere_and hGamma hGeometry hInside)) => x [hAt hBx].
  have [q hq] := hAt; exists q.
  by rewrite (hFOn x hBx).
exists B,f; split; first exact: hB.
split; first exact: hRect.
split; first exact: hSupport.
split; first exact: hFOff.
split; first exact: hFLp.
split; first exact: hFullNorm.
split; first exact: hCarrierBound.
by split.
Qed.
End IntegerMassData.
