(** Federer (1969), 4.1.28, p. 386,
    implication (4) to (5): the
    original ambient variation is rectifiable,
    its density is the positive integer
    length, and its tangent is the
    original density's associated plane.
    The separate orientation step identifies
    the actual partial orienting field. *)
From mathcomp Require Import functions all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorNorm AssociatedSubspace CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentMassSealed CurrentIntegrationCriterion OpenCurrentDensityUP
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws CurrentCompactOpenAmbientVariation
  RectifiableCurrentCharacterisationUP RectifiableTangentDensityFiniteMass
  IntegerTangentTotalCarrier RectifiableCarrierMetricData CurrentCarriedAmbientDensityVariation
  CurrentSimpleVectorEuclideanNorm EuclideanRectifiableNormPresentation WeightedRectifiableCarrier
  FiniteWeightedCarrierMetricDensity PositiveWeightedApproximateTangents
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureLpMembershipUP MeasureDensityUP MeasureDensity
  RadonBorelRegularity SummableRealFunctionUP BorelRegularMeasureUP
  HausdorffMeasure RectifiableSetUP PartialFunctionUP PartialFunctionBasic
  OpenSubspaceMeasure MetricDensities MeasureApproximateTangentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section AmbientMetricGeometry.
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
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Variable T : @current_space R h2 n U hU m.
Hypothesis hCompact : @compact XT (@current_support R h2 n U hU m T).
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation Gamma := (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT).

(** Source for [integer_tangent_ambient_metric_geometry]:
    the rectifiability, integer density and
    associated-tangent assertions in 4.1.28(5),
    pp. 385--386, derived from condition
    (4). The normalized representation evidence
    only types the already defined variation.
    Its existence follows separately from
    the original summable density. *)
Theorem integer_tangent_ambient_metric_geometry :
  @is_integer_tangent_density_current R h2 n m U hU T ->
  exists B : set X, exists g : X -> real_norm_metric_space hVN,
    measure_measurable H B /\ @is_measure_m_rectifiable R IT H m B /\
    B `<=` (@current_support R h2 n U hU m T) /\
    is_measure_lp_function (measure_restrict H B) 1%R (partial_function_total g) /\
    @is_locally_integrable_open_current_density R h2 n m U
      (@open_subspace_measure R XT U (measure_restrict H B))
      (fun x : UT => g (set_val x)) /\
    @is_current_integration_representation R h2 n m U hU T
      (@open_subspace_measure R XT U (measure_restrict H B))
      (fun x : UT => g (set_val x)) /\
    Gamma = measure_with_density (measure_restrict H B)
      (real_total_integrand (fun x => VN (g x))) /\
    @is_measure_m_rectifiable R XT Gamma m U /\
    measure_almost_everywhere (measure_restrict H B) [set x |
      exists q : nat, simple (g x) /\ (0 < q)%N /\ VN (g x) = q%:R /\
      partial_function_graph (@metric_density R XT m Gamma) x (q%:R)%:E /\
      measure_approximate_tangent_cone hNX Gamma m x = [set z | FedererSimple.T (g x) z]].
Proof.
move=> hOriginal.
have [B [g [hB [hRect [hSupport [hLp [hInteger [hField [hRep hAllVariation]]]]]]]]] :=
  @integer_tangent_total_carrier R h2 n m U hU T hCompact hOriginal.
pose mu := measure_restrict H B.
pose k := fun x => VN (g x).
have [hMu [hMuBorel [hMuFinite [hDomination hOne]]]] :=
  @rectifiable_carrier_metric_data R n m B hB hRect.
have hVariation := hAllVariation hT.
have hGamma := @current_open_ambient_variation_measure R h2 n m U hU T hT.
have hGammaRadon := @current_compact_open_ambient_variation_radon R h2 n m U hU T hT hCompact.
have hGammaBorel := radon_borel_regular hGamma hGammaRadon.
have hMassFinite := @rectifiable_tangent_density_finite_mass R h2 n m U hU T hOriginal.
have hGammaFinite : (Gamma setT < +oo)%E.
  by rewrite (@current_open_ambient_variation_total R h2 n m U hU T hT).
have hGammaUFinite : (Gamma U < +oo)%E.
  by rewrite (@current_open_ambient_variation_domain_total R h2 n m U hU T hT).
have hDensity : is_measure_density mu (real_total_integrand k) Gamma.
  rewrite hVariation; exact: measure_with_density_laws.
have hKNonnegative x : (0 <= k x)%R.
  exact: real_seminorm_nonnegative hVN.1 (g x).
have hKSummable := @current_total_lone_mass_summable R h2 n m mu hMu g hLp.
have [c hKIntegral] := hKSummable.
have hKMeasurable := hKIntegral.1.
have hMassInteger : measure_almost_everywhere mu [set x |
    exists q : nat, simple (g x) /\ (0 < q)%N /\ k x = q%:R /\
    measure_approximate_tangent_cone hNX mu m x = [set z | FedererSimple.T (g x) z]].
  apply: (@measure_almost_everywhere_mono R X mu hMu _ _ _ hInteger)
    => x [q [hSimple [hQ [hEuclidean hTangent]]]].
  exists q; split; first exact hSimple.
  split; first exact hQ.
  split; last exact hTangent.
  rewrite /k (@current_simple_vector_euclidean_norm R h2 n m (g x)
    (fun _ => hSimple)).
  exact hEuclidean.
have hLower : measure_almost_everywhere mu [set x | (1 <= k x)%R].
  apply: (@measure_almost_everywhere_mono R X mu hMu _ _ _ hMassInteger)
    => x [q [_ [hQ [hNorm _]]]].
  change (is_true (1 <= k x)); by rewrite hNorm ler1n.
have hMetricDensity := @finite_weighted_carrier_metric_density R n m mu k
  hMu hMuBorel hMuFinite hKSummable hKNonnegative hOne.
rewrite -hVariation in hMetricDensity.
have hTangents := @positive_weighted_approximate_tangents R X NX hNX m mu Gamma k
  hMu hGamma hMuBorel hGammaBorel hMuFinite hGammaFinite hDomination
  hDensity hKMeasurable hKNonnegative hLower.
have hRectNorm := @euclidean_rectifiable_norm_presentation R n m B hRect.
have hGammaRect := @weighted_rectifiable_carrier R XT m H Gamma B U
  (real_total_integrand k) hRectNorm hDensity hGamma hGammaUFinite.
have hGeometry : measure_almost_everywhere mu [set x |
    exists q : nat, simple (g x) /\ (0 < q)%N /\ VN (g x) = q%:R /\
    partial_function_graph (@metric_density R XT m Gamma) x (q%:R)%:E /\
    measure_approximate_tangent_cone hNX Gamma m x = [set z | FedererSimple.T (g x) z]].
  apply: (@measure_almost_everywhere_mono R X mu hMu _ _ _
    (measure_almost_everywhere_and hMu hMassInteger
      (measure_almost_everywhere_and hMu hMetricDensity hTangents)))
    => x [[q [hSimple [hQ [hNorm hCarrierTangent]]]] [hDensityAt hTangentAt]].
  exists q; split; first exact hSimple.
  split; first exact hQ.
  split; first exact hNorm.
  split.
  - change (partial_function_graph (@metric_density R XT m Gamma) x (k x)%:E) in hDensityAt.
    by rewrite hNorm in hDensityAt.
  - exact: eq_trans (esym hTangentAt) hCarrierTangent.
exists B,g; split; first exact hB.
split; first exact hRect.
split; first exact hSupport.
split; first exact hLp.
split; first exact hField.
split; first exact hRep.
split; first exact hVariation.
split; first exact hGammaRect.
exact hGeometry.
Qed.
End AmbientMetricGeometry.
