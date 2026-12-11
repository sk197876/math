(** Federer (1969), 4.3.2 (3), pp. 438-439: slices of normal currents.

    "(3) If T in N_(m,K)(U), then <T,f,y> in N_(m-n,K)(U) for L^n
    almost all y."  Proof, p. 439: "We prove (3) by applying (2) to T
    and dT."  Here (2) enters through the bound M<S,f,y> <=
    Lip(f|K)^n Theta^n(f# ||S||, y) < infinity for L^n almost all y,
    S = T and S = dT (SlicePropertiesMass.v), and dT is related to the
    slices by d<T,f,y> = (-1)^n <dT,f,y> (4.3.1, p. 437). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms AlternatingPairing PairingLinear CovectorProducts
  ExteriorDeterminant EuclideanCoordinateForms CurrentDomain CurrentSpaces
  CurrentCoefficientNorms CurrentMultivectorDual MultivectorDualUP
  MultivectorDualSealed CurrentDensityAction FlatCurrentsUP
  CompactSummableFieldUP CompactSummableFieldSealed CompactSummableFieldLaws
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  EuclideanBallVolume EuclideanClosedBallVolume BaireFunctions
  ClosedCharacteristicBaire BairePostcomposition NormMetricScaleContinuity
  MetricClosedBalls CharacteristicFunctionUP MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP MeasureIntegralUP
  SummableRealFunctionUP MeasureIntegralUniqueness MeasureSubsetIntegral
  HomogeneousAnnulusPolar PartialFunctionUP ExtendedRealOrderTopology
  LocalAbsoluteIntegrability SummablePrimitiveDifferentiation
  MeasureDerivationContext CenteredBallRelations CoveringRelationLimits
  MeasureMeanFunction MeasureDifferentiation BallIntegralQuotientLimitUP
  CoveringBallIntegralQuotientLimit
  CurrentLipschitzLebesgueActionLebesguePoints RealMetricBackground ComassUP
  Comass TopExteriorNorm CurrentSimpleVectorEuclideanNorm
  EuclideanTopCurrentMass ExteriorFrameUnitNorm ExteriorNorm
  CurrentZeroCovectorMaps CurrentDiracDensity GradedComponents
  SimpleZeroDegree ExteriorAlgebra ExteriorPowers FiniteExteriorPowers
  ExteriorQuotient FiniteCoordinates AlternatingZero MapSliceTopAction
  NormClassZeroTopology OpenLocalLipschitzCompact LipschitzUP SmoothCompactSet
  SmoothFunctionTopology SmoothFunctionSeminormFamily
  SmoothDerivativeSeminormUP SmoothTestSpaces CurrentMassSealed
  CurrentMassBasic CurrentMassRepresentation CurrentFiniteMassRepresentation
  CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP CurrentRadonSupport CurrentBoundary
  CurrentTestExteriorDerivative FlatCurrentBoundary FlatCurrentFinite
  CurrentFlatNorm CurrentFlatFormSeminormLaws CurrentFlatDualSeminormSealed
  CurrentFlatDualSeminormBasic CurrentFlatMinimum
  FlatCurrentAttainedFlatFilling MeasureSplit SummableRealArithmetic
  MeasureIntegralComparison MeasureCharacteristicIntegral
  PartialExtendedOrderLoci RadonMeasureUP BorelRegularMeasureUP
  TopologicalBorel IsotropyGroupTopology MeasurePushforward
  MeasureBinaryAddition BorelRegularMeasureAddition
  CompactSupportedPushforwardRegularity MetricSubsetBackground
  RadonBorelRegularity MapSliceImage MapSliceMassBound MapSliceFlatBound
  MapSliceBallForm MapSliceCurrent MapSliceLimitExtension CurrentEvaluation
  CurrentPointEvaluation MapSliceDensityMeasure MapSliceDefinition
  MapSliceExistence MapSliceLocalFlat CurrentMassFiniteAlgebra
  CurrentSupportGeometry NormalCurrentsUP CompactRepresentedCurrentMass
  FlatCurrentBoundary MapSliceContinuity MapSliceSliceLaws
  SlicePropertiesMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SlicePropertiesNormal.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation slice_at k T hT y Z:=
  (@is_map_slice_at R h2 N n k U hU f hLocal T hT y Z).
Local Notation slice k T hT y:=(@map_slice R h2 N n k U hU f hLocal T hT y).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Variable K:smooth_compact_set hNX U.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation NormalK d:=(@normal_currents_supported_in R h2 N U hU d K).

(** Source for [slice_mass_almost_finite]: "M<T,f,y> < infinity for L^n
    almost all y" whenever T in F_(m,K)(U) and M(T) < infinity,
    Federer 4.3.2, p. 439, from (2); also spt <T,f,y> c K, from
    4.3.1, p. 437.  Supporting lemma. *)
Lemma slice_mass_almost_finite k (T:C (k+n)) (hFlat:FlatK (k+n) T)
    (hFin:(M (k+n) T< +oo)%E) (hT:flat (k+n) T):
  measure_almost_everywhere Leb [set y|slice_at k T hT y (slice k T hT y) /\
    (M k (slice k T hT y)< +oo)%E /\
    @current_support R h2 N U hU k (slice k T hT y) `<=`
      smooth_compact_carrier K].
Proof.
have[mu [_ [_ [hAE _]]]]:=
  slice_mass_density_bound hLocal hLeast hFlat hFin hT.
have[mu' [_ [_ [_ [_ hAE']]]]]:=@federer_4_3_1_slice_existence R h2 N n k U
  hU f hLocal K L hLeast T hFlat hT.
apply:(measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hAE hAE')).
move=>y [[t [_ [_ [hS hM]]]] [t' [_ [_ [_ [_ [hSpt _]]]]]]].
by split=>//;split=>//;apply:(le_lt_trans hM);exact:ltry.
Qed.

(** Source for [federer_4_3_2_3]: "(3) If T in N_(m,K)(U), then
    <T,f,y> in N_(m-n,K)(U) for L^n almost all y", Federer 4.3.2 (3),
    p. 438.  Direct formalisation for m = k + n; the conclusion also
    records that <T,f,y> exists.  Proof of p. 439: (2) applied to T
    and dT, and d<T,f,y> = (-1)^n <dT,f,y> (4.3.1, p. 437). *)
Theorem federer_4_3_2_3 k (T:C (k+n)) (hT:flat (k+n) T):
  NormalK (k+n) T->
  measure_almost_everywhere Leb [set y|slice_at k T hT y (slice k T hT y) /\
    NormalK k (slice k T hT y)].
Proof.
move=>hN.
have hTK:=map_slice_normal_flat hN.
have hMT:=@compact_represented_current_finite_mass R h2 N (k+n) U hU T
  hN.1.1.1 hN.1.2.
have hAE:=slice_mass_almost_finite hTK hMT hT.
move:T hT hN hTK hMT hAE;case:k=>[|j] T hT hN hTK hMT hAE.
  apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y [hS [hM hSpt]].
  split=>//;split;last exact:hSpt.
  split;last exact:(@current_support_compact_bound R h2 N 0 U hU K _ hSpt).
  split=>//.
  exact:(@current_finite_mass_representation R h2 N 0 U hU _ hM).
have hBK:=@flat_current_boundary_supported R h2 N (j+n) U hU K T hTK.
have hBM:=@compact_represented_current_finite_mass R h2 N (j+n) U hU _
  hN.1.1.2 (@current_support_compact_bound R h2 N (j+n) U hU K _
    (@flat_current_supported_support R h2 N (j+n) U hU K _ hBK)).
have hB:flat (j+n) (bd (j+n) T):=ex_intro _ K hBK.
have hAEB:=slice_mass_almost_finite hBK hBM hB.
apply:(measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hAE hAEB)).
move=>y [[hS [hM hSpt]] [_ [hMB _]]].
split=>//;split;last exact:hSpt.
split;last exact:(@current_support_compact_bound R h2 N j.+1 U hU K _ hSpt).
split;first exact:(@current_finite_mass_representation R h2 N j.+1 U hU _ hM).
change (@is_integration_representable_current R h2 N j U hU
  (bd j (slice j.+1 T hT y))).
rewrite (federer_4_3_1_slice_boundary hB hS).2.
apply:current_finite_mass_representation.
rewrite -[X in M j X]addr0.
apply:current_finite_mass_linear_combination=>//.
by rewrite current_mass_zero;exact:ltry.
Qed.

End SlicePropertiesNormal.
