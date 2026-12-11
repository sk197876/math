(** Federer (1969), 4.3.2 (2), p. 439, fourth conclusion, for Borel
    sets: "moreover integral ||<T,f,y>|| (v) dL^n y = ||T restricted
    f^# Omega|| (v) for every bounded real valued Baire function v on
    U", in the case v = the characteristic function of a Borel subset
    A of U.

    ||<T,f,y>|| is the variation measure of 4.1.7, p. 358, whenever
    M<T,f,y> < infinity; this holds for L^n almost all y by the second
    conclusion of (2).  Elsewhere the integrand is set to 0
    (slice_finite_variation), which does not affect the integral.

    Route (divergence; Federer replaces T by T restricted v for 0 <= v
    in D^0(U) and then uses linearity and approximation): the abstract
    squeeze slice_squeeze_integral (SlicePropertiesVariationSqueeze.v)
    is applied with the Borel sets and the open sets of U.  Its
    hypotheses are the measure laws of the variations (4.1.7, 2.2.5),
    the outer regularity of the Radon measure ||T restricted f^#
    Omega|| (2.2.5, p. 61), the upper bound for open sets
    (SlicePropertiesOpenVariation.v), and the identity integral
    M<T,f,y> dL^n y = M(T restricted f^# Omega) of (2) with Phi = 1. *)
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
  SlicePropertiesFiniteVariation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceVariationSets.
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
Variable hS:rep k S.
Local Notation mu:=(var k S hS).
Local Notation MW W hW d:=(@CurrentMass.value R h2 N d W hW).
Local Notation res W hW hWU d P:=
  (@current_open_restriction R h2 N d W U hW hU hWU P).

(** Source for [slice_variation_outer]: ||T restricted f^# Omega|| is
    a Radon measure (4.1.7, p. 358), hence ||S||(A) = inf {||S||(V) : V
    open, A c V} (2.2.5, p. 61); used for the fourth conclusion of
    Federer 4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_variation_outer (A:set UT) (e:R):0<e->
  exists V,open V /\ A `<=` V /\ (mu V<=mu A+e%:E)%E.
Proof.
move=>he;apply:contrapT=>hN.
have hr:=distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N k U hU S hS)).
have hm:=slice_variation_measure hS.
have hle:(mu A+e%:E<=mu A)%E.
  apply:(radon_outer_greatest hr)=>V hV hAV.
  rewrite leNgt;apply/negP=>hlt;apply:hN.
  by exists V;split=>//;split=>//;exact:ltW.
have hfA:mu A \is a fin_num.
  rewrite ge0_fin_numE ?(measure_nonnegative hm)//.
  apply:(le_lt_trans (measure_mono hm (@subsetT _ A))).
  rewrite -current_represented_mass_total.
  exact:(slice_volume_contraction_finite hLocal hLeast hFlat hFin hT).
move:hle;rewrite -(fineK hfA) -EFinD lee_fin;lra.
Qed.

(** Source for [slice_variation_open_bound]: "integral^* ||<T,f,y>||
    (V) dL^n y <= ||T restricted f^# Omega|| (V)" for open subsets V of
    U, Federer 4.3.2 (2), p. 439 (fourth conclusion; see
    SlicePropertiesOpenVariation.v).  Supporting lemma. *)
Lemma slice_variation_open_bound (V:set UT):open V->
  (measure_upper_integral Leb (partial_function_total
    (fun y:YT=>slice_finite_variation (slice T hT y) V))<=mu V)%E.
Proof.
move=>hV;have[W [hW [hWU <-]]]:=slice_open_subspace hU hV.
apply:(le_trans _ (slice_open_variation_upper_integral hLeast hR hFlat hFin
  hS hW hWU)).
apply:slice_variation_upper_mono=>y.
exact:slice_finite_variation_restriction.
Qed.

(** Source for [slice_variation_total_bound]: "integral |Phi(y)|
    M<T,f,y> dL^n y = M[T restricted f^# (Phi ^ Omega)]" for Phi = 1,
    Federer 4.3.2 (2), p. 438: ||S||(U) = M(S) is at most the lower
    integral of ||<T,f,y>||(U) = M<T,f,y> (L^n almost all y).
    Supporting lemma. *)
Lemma slice_variation_total_bound:
  (mu setT<=measure_lower_integral Leb (partial_function_total
    (fun y:YT=>slice_finite_variation (slice T hT y) setT)))%E.
Proof.
have hOne:is_slice_bounded_baire_function (fun _:Y=>1:R).
  split;first exact:baire_real_constant.
  by exists 1;split=>[|y];rewrite ?normr1 ?ler01.
have[_ [hl _]]:=federer_4_3_2_2_mass hLocal hLeast hR hFlat hFin hT hOne.
have hPO:PhiOmega (fun _:Y=>1:R)=fun _:Y=>Omega.
  by apply:funext=>y;rewrite /slice_scalar_volume_form scale1r.
rewrite hPO in hl.
have hLe:measure_almost_everywhere Leb (partial_extended_le_locus
    (partial_function_total
      (fun y:YT=>(`|1:R|%:E*M k (slice T hT y))%E))
    (partial_function_total
      (fun y:YT=>slice_finite_variation (slice T hT y) setT))).
  apply:(measure_almost_everywhere_mono hLeb _
    (slice_mass_image_density hLeast hR hFlat hFin hS)).
  move=>y [t [_ [_ [_ hMt]]]].
  have hF:(M k (slice T hT y)< +oo)%E by apply:(le_lt_trans hMt);exact:ltry.
  exists (`|1:R|%:E*M k (slice T hT y))%E,
    (slice_finite_variation (slice T hT y) setT);split;first by [].
  split;first by [].
  rewrite (slice_finite_variation_value
    (current_finite_mass_representation hF) setT hF).
  by rewrite -current_represented_mass_total normr1 mul1e.
apply:(le_trans _ (measure_lower_integral_monotone hLeb hLe)).
by rewrite hl (current_represented_mass_total hS).
Qed.

(** Source for [slice_variation_borel_integral]: "integral ||<T,f,y>||
    (v) dL^n y = ||T restricted f^# Omega|| (v)", Federer 4.3.2 (2),
    p. 439, fourth conclusion, for v the characteristic function of a
    Borel subset A of U: y |-> ||<T,f,y>||(A) is L^n integrable (2.4.2,
    p. 81) with integral ||T restricted f^# Omega||(A).  Supporting
    theorem (Borel sets; the endpoint for bounded Baire v is in
    SlicePropertiesVariationFunctions.v). *)
Theorem slice_variation_borel_integral (A:set UT):borel_set A->
  is_measure_integral Leb (partial_function_total
    (fun y:YT=>slice_finite_variation (slice T hT y) A)) (mu A).
Proof.
pose m:=fun (y:YT) (B:set UT)=>slice_finite_variation (slice T hT y) B.
have hPT:borel_set (@setT UT) by exact:(open_borel_set (@openT UT)).
have hPc:forall B:set UT,borel_set B->borel_set (~`B).
  by move=>B;exact:borel_set_complement.
have hm0:forall y B,(0<=m y B)%E by move=>y B;exact:slice_finite_variation_ge0.
have hmfin:forall y,(m y setT< +oo)%E.
  by move=>y;exact:slice_finite_variation_finite.
have hmmono:forall y (B1 B2:set UT),B1 `<=` B2->(m y B1<=m y B2)%E.
  by move=>y B1 B2;exact:slice_finite_variation_mono.
have hmadd:forall y (B:set UT),borel_set B->(m y B+m y (~`B)=m y setT)%E.
  by move=>y B;exact:slice_finite_variation_split.
have hs0:forall B,(0<=mu B)%E.
  by move=>B;exact:(measure_nonnegative (slice_variation_measure hS)).
have hsfin:(mu setT< +oo)%E.
  rewrite -current_represented_mass_total.
  exact:(slice_volume_contraction_finite hLocal hLeast hFlat hFin hT).
have hsadd:forall B:set UT,borel_set B->(mu B+mu (~`B)=mu setT)%E.
  by move=>B;exact:slice_variation_split.
have hout:forall B:set UT,borel_set B->forall e:R,0<e->
    exists V,open V /\ B `<=` V /\ (mu V<=mu B+e%:E)%E.
  by move=>B _ e;exact:slice_variation_outer.
have hup:forall V:set UT,open V->(measure_upper_integral Leb
    (partial_function_total (fun y=>m y V))<=mu V)%E.
  exact:slice_variation_open_bound.
have htot:(mu setT<=measure_lower_integral Leb
    (partial_function_total (fun y=>m y setT)))%E.
  exact:slice_variation_total_bound.
exact:(slice_squeeze_integral hLeb hPT hPc hm0 hmfin hmmono hmadd hs0 hsfin
  hsadd hout hup htot).
Qed.

End SliceVariationSets.
