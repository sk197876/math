(** Federer (1969), 4.1.28, p. 386,
    implication (4) to (5): the
    original orienting field is eta/|eta|,
    and the original variation has the
    positive integer density |eta|. The
    proof retains the actual partial
    orientation, original open domain and
    literal degree-zero simplicity convention. *)
From mathcomp Require Import functions all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading AssociatedSubspace CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentOrientationSealed
  CurrentOpenAmbientVariationSealed CurrentRepresentedDensityVariation
  CurrentDensityOrientationLowerBound CurrentSimpleMassNormalisation
  IntegerTangentAmbientMetricGeometry RectifiableCurrentCharacterisationUP
  RectifiableTangentDensityFiniteMass RectifiableTangentCarrierTraceRadon
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureDensityUP MeasureDensity MeasureDensityNullSets
  PartialFunctionUP SummableRealFunctionUP OpenCurrentDensityUP
  OpenSubspaceMeasure SubspaceBorelRegularMeasure OpenSubspaceAlmostPullback
  HausdorffMeasure RectifiableSetUP MetricDensities MeasureApproximateTangentUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section OriginalNormalisedCharacterisation.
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
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Variable T : @current_space R h2 n U hU m.
Hypothesis hCompact : @compact XT (@current_support R h2 n U hU m T).

(** Source for [integer_tangent_density_normalised_rectifiable]:
    the complete implication (4) to
    (5) of 4.1.28, pp. 385--386.
    Finite mass and the actual
    normalized representation are derived from
    the original Hausdorff L1 action.
    No upper bound on multiplicity,
    normality or additional representation
    hypothesis is imposed. *)
Theorem integer_tangent_density_normalised_rectifiable :
  @is_integer_tangent_density_current R h2 n m U hU T ->
  @is_integer_normalised_rectifiable_current R h2 n m U hU T.
Proof.
move=> hOriginal.
have hMass := @rectifiable_tangent_density_finite_mass R h2 n m U hU T hOriginal.
pose hT := @rectifiable_tangent_density_representation R h2 n m U hU T hOriginal.
pose Gamma := @CurrentOpenAmbientVariation.value R h2 n m U hU T hT.
pose mu := @NormalisedCurrent.measure R h2 n m U hU T hT.
pose O := @CurrentOrientation.value R h2 n m U hU T hT.
have [B [g [hB [hRect [hSupport [hLp [hField [hRep [hAmbient [hGammaRect hGeometry]]]]]]]]]] :=
  @integer_tangent_ambient_metric_geometry R h2 n m U hU T hCompact hT hOriginal.
pose gamma := measure_restrict H B.
pose tau := @open_subspace_measure R XT U gamma.
pose xi := fun x : UT => g (set_val x).
have hGamma := measure_restrict_is_measure (@hausdorff_measure_is_measure R IT m) B.
have hTau := @subspace_image_measure_laws R XT U gamma hGamma.
have hTauRadon := @rectifiable_tangent_carrier_trace_radon R n m U hU B hB hRect.
have hGeometryTau := @open_subspace_almost_pullback R X gamma U _ hGamma hGeometry.
have hLower : measure_almost_everywhere tau [set x : UT | (1 <= VN (xi x))%R].
  apply: (@measure_almost_everywhere_mono R UT tau hTau _ _ _ hGeometryTau)
    => x [q [_ [hQ [hNorm _]]]].
  change (is_true (1 <= VN (g (set_val x)))); by rewrite hNorm ler1n.
have hOrientation := @current_density_lower_bound_original_orientation R h2 n m U hU
  tau hTau hTauRadon xi hField T hRep hT hLower.
have hVariation := @current_represented_original_variation R h2 n m U hU
  tau hTau hTauRadon xi hField T hRep hT.
have hDensity : is_measure_density tau
    (real_total_integrand (fun x : UT => VN (xi x))) mu.
  rewrite /mu hVariation; exact: measure_with_density_laws.
pose Good := [set x : UT | exists v : V, exists q : nat,
  partial_function_graph O x v /\ simple v /\ (0 < q)%N /\
  partial_function_graph (@metric_density R XT m Gamma) (set_val x) (q%:R)%:E /\
  measure_approximate_tangent_cone hNX Gamma m (set_val x) = [set z | FedererSimple.T v z]].
have hGoodTau : measure_almost_everywhere tau Good.
  apply: (@measure_almost_everywhere_mono R UT tau hTau _ _ _
    (measure_almost_everywhere_and hTau hGeometryTau hOrientation))
    => x [[q [hSimple [hQ [hNorm [hDensityAt hTangent]]]]] hOrientationAt].
  have hPositive : (0 < VN (g (set_val x)))%R by rewrite hNorm ltr0n.
  have [hNormalisedSimple hAssociated] :=
    @current_simple_mass_normalisation R h2 n m (g (set_val x)) hSimple hPositive.
  exists ((VN (g (set_val x)))^-1 *: g (set_val x)),q.
  split; first exact hOrientationAt.
  split; first exact hNormalisedSimple.
  split; first exact hQ.
  split; first exact hDensityAt.
  exact: eq_trans hTangent (esym hAssociated).
split; first exact hMass.
exists hT; split; first exact hGammaRect.
exact: @measure_density_almost_everywhere R UT tau mu hTau
  (real_total_integrand (fun x : UT => VN (xi x))) Good hDensity hGoodTau.
Qed.
End OriginalNormalisedCharacterisation.
