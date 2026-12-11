(** Federer (1969), 4.1.28, p. 386,
    implication (4) to (5): retain
    the original Hausdorff carrier and
    density values while applying the
    Radon representation of 4.1.7.
    Total extension serves only the
    integration proof; it preserves every
    original partial density value. *)
From mathcomp Require Import functions all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm AssociatedSubspace CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentIntegrationCriterion OpenCurrentDensityUP
  NormalisedCurrentSealed CurrentOpenAmbientVariationSealed
  MeasureUP MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  MeasureLpMembershipUP MeasureDensity RadonMeasureUP RadonBorelRegularity
  HausdorffMeasure RectifiableSetUP MeasureApproximateTangentUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionUP
  SummableRealFunctionUP OpenSubspaceMeasure
  RectifiableCurrentCharacterisationUP RectifiableCarrierPartialDensityVariation
  MeasurableRectifiableCarrierRadon EuclideanRadonNormPresentation
  CurrentCarriedAmbientDensityVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section TotalCarrier.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Variable T : @current_space R h2 n U hU m.
Hypothesis hCompact : @compact XT (@current_support R h2 n U hU m T).

(** Source for [integer_tangent_total_carrier]:
    the first measure identity of the
    implication (4) to (5) in
    4.1.28, p. 386. The carrier,
    simplicity, positive integer length and
    tangent remain exactly those of
    condition (4). Compact support is
    the original standing hypothesis. *)
Theorem integer_tangent_total_carrier :
  @is_integer_tangent_density_current R h2 n m U hU T ->
  exists B : set X, exists g : X -> real_norm_metric_space hVN,
    measure_measurable H B /\ @is_measure_m_rectifiable R IT H m B /\
    B `<=` (@current_support R h2 n U hU m T) /\
    is_measure_lp_function (measure_restrict H B) 1%R (partial_function_total g) /\
    measure_almost_everywhere (measure_restrict H B) [set x |
      exists q : nat, simple (g x) /\ (0 < q)%N /\ EN (g x) = q%:R /\
      measure_approximate_tangent_cone hNX (measure_restrict H B) m x =
        [set z | FedererSimple.T (g x) z]] /\
    @is_locally_integrable_open_current_density R h2 n m U
      (@open_subspace_measure R XT U (measure_restrict H B))
      (fun x : UT => g (set_val x)) /\
    @is_current_integration_representation R h2 n m U hU T
      (@open_subspace_measure R XT U (measure_restrict H B))
      (fun x : UT => g (set_val x)) /\
    forall hT : @is_integration_representable_current R h2 n m U hU T,
      @CurrentOpenAmbientVariation.value R h2 n m U hU T hT =
      measure_with_density (measure_restrict H B)
        (real_total_integrand (fun x => VN (g x))).
Proof.
move=> [B [hB [hRect [hSupport [eta [hLp [hAction hInteger]]]]]]].
have hBU : B `<=` U by move=> x hX; exact: (hSupport x hX).1.
have [g [hExtension [hGLp [hField [hRep _]]]]] :=
  @rectifiable_carrier_partial_density_variation R h2 n m U hU B hB hRect hBU
    eta T hLp hAction.
pose gamma := measure_restrict H B.
have hH := @hausdorff_measure_is_measure R IT m.
have hGamma := measure_restrict_is_measure hH B.
pose P := [set x | exists v : V, exists q : nat,
  partial_function_graph eta x v /\ simple v /\ (0 < q)%N /\ EN v = q%:R /\
  measure_approximate_tangent_cone hNX gamma m x = [set z | FedererSimple.T v z]].
have hIntegerGamma : measure_almost_everywhere gamma P.
  change (H (B `\` P) = 0%E).
  exact hInteger.
have hTotalInteger : measure_almost_everywhere gamma [set x |
    exists q : nat, simple (g x) /\ (0 < q)%N /\ EN (g x) = q%:R /\
    measure_approximate_tangent_cone hNX gamma m x = [set z | FedererSimple.T (g x) z]].
  apply: (@measure_almost_everywhere_mono R X gamma hGamma _ _ _ hIntegerGamma)
    => x [v [q [hValue [hSimple [hQ [hNorm hTangent]]]]]].
  have hG := hExtension x v hValue.
  exists q; by rewrite hG.
exists B,g; split; first exact hB.
split; first exact hRect.
split; first exact hSupport.
split; first exact hGLp.
split; first exact hTotalInteger.
split; first exact hField.
split; first exact hRep.
move=> hT.
have hRadon := @measurable_rectifiable_carrier_radon R n m B hB hRect.
have hNormRadon := @euclidean_radon_norm_presentation R n gamma hGamma hRadon.
have hRegular := @radon_borel_regular R XT gamma hGamma hNormRadon.
have hFinite : (gamma setT < +oo)%E.
  by rewrite /gamma /measure_restrict setIT; exact: hRect.2.
have hCarried : gamma (~` U) = 0%E.
  exact (@measure_restrict_outside_null R _ _ hH B (~` U)
    (fun x hOutside hInside => hOutside (@hBU x hInside))).
exact: @current_carried_ambient_density_variation R h2 n m gamma hGamma g hGLp
  U hU hRegular hFinite hCarried T hRep hT hCompact.
Qed.
End TotalCarrier.
