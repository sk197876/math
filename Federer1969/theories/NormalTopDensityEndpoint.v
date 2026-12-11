(** Federer (1969), 4.5.8, p. 482, for n = d + 1: "gamma(x) =
    <S,p,x>(Y_{n+1}) for L^n almost all x in R^n", the slices being
    representable by integration and Y_{n+1} summable on them, and "We
    also see from 4.3.2 (1) that, for phi in D^n(R^n),
    T(phi) = [S restricted p^# phi](Y_{n+1}) =
    int <e_1,...,e_n, phi(x)> <S,p,x>(Y_{n+1}) dL^n x".  Endpoint
    [federer_4_5_8_density]: the first conjunct is
    [normal_top_slice_height_integral], the second
    [normal_top_density_outer_limit] with the auxiliary form chi of
    [normal_top_density_cover]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  AlternatingForms AlternatingZero ExteriorGrading CurrentCoefficientNorms
  MultivectorDualUP
  MultivectorDualSealed CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalCurrentsUP FlatCurrentsUP
  LocallyNormalScalarContraction CurrentNormalOriginalFlat MeasureUP
  MeasureAlmostUP MeasureAlmostBasic EuclideanLebesgueDimensions LipschitzUP
  LipschitzConstantSealed OpenLocalLipschitzCompact SmoothCompactSet
  SmoothCompactExhaustionUP SmoothCompactExhaustionExistence SmoothTestSpaces
  SmoothTestEvaluation CurrentSupportGeometry CurrentTestFormProduct
  CurrentContraction CurrentScalarCutoffs CurrentLocalRepresentation
  CurrentRepresentableSmoothProducts MapSliceDefinition MapSliceSliceLaws
  MapSliceLocalFlat SlicePropertiesNormal NormalTopSlab NormalTopSlabForm
  NormalTopSliceBasic NormalTopCoefficient NormalTopForms NormalTopStatement
  NormalTopCutoffDerivative NormalTopDensityTests NormalTopPullbackForm
  NormalTopDensityContraction NormalTopSliceFormula NormalTopVolumeCoefficient
  NormalTopSliceNormal SlicePropertiesIntegral SlicePropertiesMassIntegral
  MapSliceContinuity CompactRepresentedCurrentMass BaireFunctions
  CurrentMassSealed MeasureIntegralUP PartialFunctionUP RealMetricBackground
  SmoothFormPullbackUP SmoothFormPullbackSealed CurrentDegreeTransport
  MapSliceSmoothContraction MapSliceBallForm NormalTopPullbackField
  NormalTopGauge ContinuousVectorFamily CompactContinuousVectorFields
  DistributionVariationDomain FunctionLatticeUP CompactSupportFunctionUP
  RealNormUP DistributionSubspaceTestValues PartialFunctionBasic
  SummableRealFunctionUP NormalTopDensityMass NormalTopDensityMixed
  NormalTopDensityIdentity NormalTopFunctional NormalTopIntegrable
  NormalTopSliceSupport NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP DistributionIntegralFieldUP
  NormalisedCurrentSealed CurrentZeroCovectorMaps ExtendedRealOrderLimit
  NormalTopCutoff NormalTopDensityEvaluation NormalTopDensityLimit
  NormalTopDensityInner NormalTopDensityDomination NormalTopDensityCover
  NormalTopHeightIntegral NormalTopSliceHeightBound CurrentSliceFlatLength
  SummableRealNormed TotalScalarMeasurability MeasurableTotalLimits
  IncreasingScalarErrors MeasureStepIntegralIdentification
  RealSequenceLimitArithmetic ExtendedRealLimitBounds RealScalarOrderLimits
  ExtendedIncreasingLimitSupremum VectorDaniellPairingMeasurability
  TotalScalarLpUP MeasureIntegralBounds MeasurableFunctionUP NormalTopDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityEndpoint.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation CB := (@current_space R h2 n setT hV n).
Local Notation action := (@current_value R h2 n setT hV n).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation ed m := (@MultivectorDual.evaluation R X m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation p := (@normal_top_projection R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation Yf := (@normal_top_height_function R n).
Local Notation Q S := (normal_top_lower_current S).
Local Notation pairing S phi :=
  (real_total_integrand (fun x : UT => ed 0 (normal_top_density (Q S) x)
    (zf (coef phi (p (set_val x)))))).
Local Notation Zy hN y := (normal_top_slice (normal_top_locally_flat hN) y).
Local Notation gamma hN y :=
  (normal_top_slice_height (normal_top_locally_flat hN) y).

(** Source for [federer_4_5_8_density]: "gamma(x) = <S,p,x>(Y_{n+1})
    for L^n almost all x in R^n" and "We also see from 4.3.2 (1) that,
    for phi in D^n(R^n), T(phi) = [S restricted p^# phi](Y_{n+1}) =
    int <e_1,...,e_n, phi(x)> <S,p,x>(Y_{n+1}) dL^n x", Federer 4.5.8,
    p. 482, for n = d + 1, under the hypotheses of
    [federer_4_5_8_boundary].  Here <S,p,x>(Y_{n+1}) is the 4.1.5
    extension int <<S,p,x>->, Y_{n+1}> d||<S,p,x>|| (whose existence
    for L^n almost all x is part of the conclusion), gamma(x) is
    [normal_top_slice_height] and <e_1,...,e_n, phi(x)> is
    [normal_top_coefficient].  Direct formalisation. *)
Theorem federer_4_5_8_density (S : C n) (T : CB)
    (hN : @is_locally_normal_current R h2 (n + 1) setT hU n S) :
  @normal_top_radon_hypotheses R h2 n S ->
  (forall phi : DT, is_measure_integral (normal_top_variation (Q S))
    (pairing S phi) (action T phi)%:E) ->
  measure_almost_everywhere Leb [set y | rep 0 (Zy hN y) /\
    is_measure_integral (normal_top_variation (Zy hN y))
      (real_total_integrand (fun x => ed 0 (normal_top_density (Zy hN y) x)
        (zf (Yf x))))
      (gamma hN y)%:E] /\
  forall phi : DT, is_measure_integral Leb
    (real_total_integrand (fun y => coef phi y * gamma hN y))
    (action T phi)%:E.
Proof.
move=> hRad hT; split.
  exact: (@normal_top_slice_height_integral R h2 d S hN hRad).
move=> phi; have [chi hchi] := @normal_top_density_cover R h2 d phi.
exact: (@normal_top_density_outer_limit R h2 d S hN phi chi hRad hchi T
  (hT phi)).
Qed.

End NormalTopDensityEndpoint.
