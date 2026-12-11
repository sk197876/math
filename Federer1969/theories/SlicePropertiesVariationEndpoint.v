(** Federer (1969), 4.3.2 (2), p. 439, fourth conclusion: the endpoint

      "moreover integral ||<T,f,y>|| (v) dL^n y = ||T restricted f^#
      Omega|| (v) for every bounded real valued Baire function v on U".

    Statement: ||Z|| (v) is the integral (2.4.2, p. 81) of v with
    respect to ||Z||, written as the upper integral, which is shown to
    be an integral; ||<T,f,y>|| is slice_finite_variation <T,f,y>,
    the variation measure of 4.1.7, p. 358, whenever M<T,f,y> <
    infinity, which holds for L^n almost all y; slice_finite_variation
    (T restricted f^# Omega) = ||T restricted f^# Omega||.

    Route (divergence, see SlicePropertiesVariationFunctions.v): Borel
    sets (SlicePropertiesVariationSets.v), linearity, and the uniform
    approximation of v + b by greedy dyadic step functions
    (SlicePropertiesVariationKernel.v); finally v = (v + b) - b. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology num_normedtype lra.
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
  CurrentPointEvaluation MapSliceDensityMeasure
  MapSliceTestDense MapSliceDefinition CenteredFiniteDerivateRadiusLimits
  PositiveRadiusLimits PositiveRadiusFiniteApproximation DerivationIntegral
  DerivationExistence AbsoluteContinuousPart MeasureDerivates
  CurrentFlatFiniteSupport CurrentFlatDualSeminormBasic MeasureSplit
  PartialFunctionBasic PartialZeroExtension MeasureUpperIntegralMonotone
  MeasureUpperIntegralScale MeasureIntegralUniqueness MeasureIntegralBounds
  MapSliceExistence MapSliceLocalFlat CurrentMassFiniteAlgebra
  CurrentSupportGeometry ExtendedSupremumUP CurrentMassUP
  CurrentGlobalComassUP MapSliceCurrentLaws SlicePropertiesIntegral
  SlicePropertiesRestriction SlicePropertiesFlat
  CurrentMeasurableMultiplierSealed
  BoundedBaireFieldLocalIntegral BaireFunctionUP BaireRealAlgebra
  RealSubsetCharacteristicIntegral PointwiseLimit
  CompactScalarVectorIdentification ScalarApproximateTargetTopology
  LocalUniquenessExample
  MapSliceMeasureBound MapSliceFormLimit CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentMeasurableFinitePartition
  CurrentVariationSubadditive CurrentMassZeroDetection
  CurrentScaledIntegrationRepresentation CurrentRepresentedDensityVariation
  CurrentRepresentableLinear CurrentVariationCongruence MeasureFiniteClosure
  MeasureRestriction MeasureDensityUP MeasureDensity BorelFunctionUP
  BorelFunctionBasic BaireBorel MeasureUpperAlmostEquality
  BorelCharacteristicBaire
  CurrentMeasurableMultiplierUP SlicePropertiesRestrictionFunction
  SlicePropertiesMass CurrentMeasurableRestrictionVariation
  CurrentFiniteMassHomogeneity MapSliceSupport MapSliceCurrentLaws
  MeasureUpperIntegralMonotone SlicePropertiesImageMass
  MeasureUpperIntegralSubadditive MeasureIntegralNegation
  MeasureUpperIntegralScale PartialExtendedArithmetic
  PartialFunctionExtensionality MeasureIntegralBoundsOrder
  CurrentMeasurableMultiplierExistence
  CurrentMeasurableMultiplierRepresentation
  CurrentRepresentedDensityVariation CurrentVariationSubadditive
  CurrentMassFiniteAlgebra MeasureUpperIntegralNonnegative
  MeasureIntegral MeasureDensity ExtendedRealPartial
  MeasureConullZeroIntegral SlicePropertiesMassIdentity
  SlicePropertiesBoundsMeasurability CurrentOpenRestriction CurrentSlicesUP
  NormBoundedLinearTopology SlicePropertiesOpenVariation
  SlicePropertiesVariationSqueeze CurrentSupportMapTopology
  SlicePropertiesFiniteVariation SlicePropertiesVariationSets
  SlicePropertiesVariationLimit SlicePropertiesVariationKernel
  SlicePropertiesMassSubset SlicePropertiesVariationFunctions
  MeasureIntegralGraphEquivalence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceVariationEndpoint.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Omega:=(map_slice_volume_form h2 n).
Local Notation PhiOmega Phi:=(slice_scalar_volume_form h2 Phi).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation alpha:=(euclidean_unit_ball_volume R n).
Local Notation ball y r:=(@metric_closed_ball R [the metricType R of YT] y r).
Local Notation Vr:=(@centered_closed_ball_relation R [the metricType R of YT]).

Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation UT:=(current_domain R N U).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation rep d:=(@is_integration_representable_current R h2 N d U hU).
Local Notation var d P hP:=(@NormalisedCurrent.measure R h2 N d U hU P hP).
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation contraction T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi).
Local Notation quotient T hT y r:=
  (@map_slice_ball_quotient R h2 N n k U hU f hLocal T hT y r).
Local Notation slice_at T hT y Z:=
  (@is_map_slice_at R h2 N n k U hU f hLocal T hT y Z).
Local Notation slice T hT y:=(@map_slice R h2 N n k U hU f hLocal T hT y).
Local Notation fT:=(fun x:UT=>(f (set_val x):YT)).
Variable K:smooth_compact_set hNX U.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).
Variable T:C (k+n).
Hypothesis hR:rep (k+n) T.
Hypothesis hFlat:FlatK (k+n) T.
Hypothesis hFin:(M (k+n) T< +oo)%E.
Variable hT:flat (k+n) T.
Local Notation S:=(contraction T hT (fun _:Y=>Omega)).
Local Notation rt g:=(real_total_integrand g).
Local Notation sv P:=(slice_finite_variation P).

(** Source for [slice_shift_upper]: for a finite measure nu and v =
    Psi - b, integral v dnu = integral Psi dnu - b nu(Z), Federer
    2.4.4, p. 82, as used for v = (v + b) - b in 4.3.2 (2), p. 439.
    Supporting lemma. *)
Lemma slice_shift_upper (Z:choiceType) (nu:set Z->\bar R) (Psi v:Z->R)
    (b:R):is_measure nu->(nu setT< +oo)%E->(fun z=>Psi z-b)=v->
  measure_upper_integral nu (rt Psi) \is a fin_num->
  is_measure_integral nu (rt Psi) (measure_upper_integral nu (rt Psi))->
  is_measure_integral nu (rt v) (measure_upper_integral nu (rt v)) /\
  measure_upper_integral nu (rt v)=
    (fine (measure_upper_integral nu (rt Psi))-b*fine (nu setT))%:E.
Proof.
move=>hnu hnf hPv hf hI.
have hI':is_measure_integral nu (rt Psi)
    (fine (measure_upper_integral nu (rt Psi)))%:E by rewrite fineK.
have:=slice_shift_integral b hnu hnf hI';rewrite hPv=>hIv.
have hu:=measure_upper_integral_unique hIv.2.1
  (measure_upper_integral_specification nu (rt v)).
by rewrite -hu.
Qed.

(** Source for [federer_4_3_2_2_variation]: "moreover integral
    ||<T,f,y>|| (v) dL^n y = ||T restricted f^# Omega|| (v) for every
    bounded real valued Baire function v on U", Federer 4.3.2 (2),
    p. 439, fourth conclusion, for T in F_(m,K)(U), m = k + n, with
    M(T) < infinity.  Direct formalisation: M<T,f,y> < infinity for
    L^n almost all y; slice_finite_variation is the variation measure
    ||.|| of 4.1.7 for the currents of finite mass; v is integrable
    with respect to every ||<T,f,y>|| and ||T restricted f^# Omega||,
    and y |-> ||<T,f,y>|| (v) is L^n integrable (2.4.2, p. 81) with
    integral ||T restricted f^# Omega|| (v). *)
Theorem federer_4_3_2_2_variation (v:UT->R):
  @is_baire_function R UT (real_line_metric R)
    (fun x:UT=>(v x:real_line_metric R))->
  (exists b:R,forall x,`|v x|<=b)->
  [/\ measure_almost_everywhere Leb [set y|(M k (slice T hT y)< +oo)%E],
    forall hS:rep k S,sv S=var k S hS,
    forall y,is_measure_integral (sv (slice T hT y)) (rt v)
      (measure_upper_integral (sv (slice T hT y)) (rt v)),
    is_measure_integral (sv S) (rt v) (measure_upper_integral (sv S) (rt v)) &
    is_measure_integral Leb (partial_function_total
      (fun y:YT=>measure_upper_integral (sv (slice T hT y)) (rt v)))
      (measure_upper_integral (sv S) (rt v))].
Proof.
move=>hv [b0 hb0].
pose b:=`|b0|.
have hb x:`|v x|<=b by apply:(le_trans (hb0 x));exact:ler_norm.
have hb1:0<=b by exact:normr_ge0.
have hS:=slice_volume_contraction_representable hLocal hLeast hR hFlat hFin hT.
have hSF:=slice_volume_contraction_finite hLocal hLeast hFlat hFin hT.
have hmm y:=slice_finite_variation_measure (slice T hT y).
have hsm:=slice_finite_variation_measure S.
have hmfin y:=slice_finite_variation_finite (slice T hT y).
have hsfin:=slice_finite_variation_finite S.
have hsetT:is_measure_integral Leb (partial_function_total
    (fun y:YT=>sv (slice T hT y) setT)) (sv S setT).
  rewrite (slice_finite_variation_value hS setT hSF).
  exact:(slice_variation_borel_integral hLeast hR hFlat hFin hS
    (open_borel_set (@openT UT))).
have hK:=slice_kernel_set_integral hmm hsm hmfin hsfin hsetT.
pose Psi:=fun x:UT=>v x+b.
have hG j z:0<=Psi z-slice_greedy Psi (b+b) j z<=slice_greedy_scale (b+b) j.
  apply:slice_greedy_error;have:=hb z;rewrite ler_norml /Psi.
  by move=>/andP[hz1 hz2];apply/andP;split;lra.
have hs j:=slice_greedy_scale_bound j (addr_ge0 hb1 hb1).
have hinv j:=(slice_variation_kernel_greedy hLeast hR hFlat hFin hS b j hv).2.
have[hY [hfx [hIx hIL]]]:=slice_kernel_limit hLeb hmm hsm hmfin hsfin hK hG hs
  hinv.
have hPv:(fun z=>Psi z-b)=v by apply:funext=>z;rewrite /Psi addrK.
have hSv:=slice_shift_upper hsm hsfin hPv hfx hIx.
have hYv y:=slice_shift_upper (hmm y) (hmfin y) hPv (hY y).1 (hY y).2.
split.
- apply:(measure_almost_everywhere_mono hLeb _
    (slice_mass_image_density hLeast hR hFlat hFin hS)).
  move=>y [t [_ [_ [_ hMt]]]].
  by apply:(le_lt_trans hMt);exact:ltry.
- move=>hS';apply:funext=>A.
  exact:(slice_finite_variation_value hS' A hSF).
- by move=>y;exact:(hYv y).1.
- exact:hSv.1.
rewrite hSv.2.
have hIL':is_measure_integral Leb
    (rt (fun y=>fine (measure_upper_integral (sv (slice T hT y)) (rt Psi))))
    (fine (measure_upper_integral (sv S) (rt Psi)))%:E by rewrite fineK.
have:=real_total_integral_add hLeb hIL'
  (real_total_integral_scale hLeb (-b) hK).
rewrite mulNr=>hsum.
apply:(measure_integral_graph_equivalent _ hsum)=>y w;split=>hw.
  move/real_total_integrand_graph:hw=><- /=.
  by rewrite (hYv y).2 mulNr.
have hw':measure_upper_integral (sv (slice T hT y)) (rt v)=w:=hw.
by apply/real_total_integrand_graph;rewrite -hw' (hYv y).2 mulNr.
Qed.

End SliceVariationEndpoint.
