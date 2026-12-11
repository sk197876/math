(** Federer (1969), 4.3.2 (2), pp. 438-439: the image measure
    f# ||T restricted f^# Omega|| and the upper integral of M<T,f,y>.

    "T restricted f^# [B(y,rho) ^ Omega] = (T restricted f^# Omega)
    restricted f^-1 B(y,rho), M(T restricted f^# [B(y,rho) ^ Omega]) <=
    [f# ||T restricted f^# Omega||] B(y,rho) whenever y in R^n and 0 <
    rho < infinity, hence ... integral^* |Phi(y)| M<T,f,y> dL^n y <=
    integral |Phi(y)| Theta^n(f# ||T restricted f^# Omega||, y) dL^n y
    <= integral |Phi| d f# ||T restricted f^# Omega|| ... by virtue of
    2.9.7".  Proved here for Phi = 1: with S = T restricted f^# Omega
    and nu = f# ||S||, the mass of T restricted f^# [B(y,rho) ^ Omega]
    is nu B(y,rho) (equality, from slice_indicator_restriction and
    4.1.7), M<T,f,y> <= Theta^n(nu, y) for L^n almost all y, and the
    upper integral of M<T,f,y> is at most nu(R^n) = M(S). *)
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
  MeasureUpperIntegralMonotone.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceImageMass.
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
Local Notation nu:=(measure_pushforward fT mu).

(** Source for [slice_volume_contraction_finite]: "M(T restricted f^#
    phi) < infinity" for phi = Omega, Federer 4.3.1, p. 436, as used in
    4.3.2 (2), p. 438, for M(T) < infinity.  Supporting lemma. *)
Lemma slice_volume_contraction_finite:(M k S< +oo)%E.
Proof.
have[b [_ hb]]:=current_finite_mass_value hFin.
apply:(le_lt_trans (federer_4_3_1_mass_estimate hLocal hLeast hFlat hT hb
  (slice_volume_field_baire h2 n) (fun _=>map_slice_volume_form_comass h2 n))).
exact:ltry.
Qed.

(** Source for [slice_volume_contraction_support]: "spt(T restricted
    f^# phi) c f^-1(spt phi) cap spt T", Federer 4.3.1, p. 435, for phi
    = Omega and spt T in K, as used in 4.3.2, p. 439.  Supporting
    lemma. *)
Lemma slice_volume_contraction_support:
  @current_support R h2 N U hU k S `<=` smooth_compact_carrier K.
Proof.
move=>x hx.
have[_ hxT]:=federer_4_3_1_support (slice_volume_field_baire h2 n) hx.
exact:(flat_current_supported_support hFlat hxT).
Qed.

(** Source for [slice_image_variation_derivation]: f# ||T restricted
    f^# Omega|| is a finite Borel regular measure over R^n, so that
    2.9.5-2.9.7 apply to it, Federer 4.3.2, p. 439 ("by virtue of
    2.9.7").  Supporting lemma. *)
Lemma slice_image_variation_derivation:
  @is_derivation_measure R [the metricType R of YT] nu.
Proof.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N k U hU S hS)).
have hPm:=@measure_pushforward_is_measure R UT YT fT _ hm.
constructor=>//.
  exact:(map_slice_image_variation_borel_regular hLocal hS
    slice_volume_contraction_support slice_volume_contraction_finite).
move=>B _.
apply:(le_lt_trans (@measure_mono R YT _ hPm B setT (@subsetT _ _))).
rewrite /measure_pushforward preimage_setT -current_represented_mass_total.
exact:slice_volume_contraction_finite.
Qed.

(** Source for [slice_image_variation_total]: f# ||T restricted f^#
    Omega|| (R^n) = M(T restricted f^# Omega), Federer 4.1.7, p. 358,
    as used in 4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_image_variation_total:nu setT=M k S.
Proof.
by rewrite /measure_pushforward preimage_setT -current_represented_mass_total.
Qed.

(** Source for [slice_ball_contraction_mass]: "M(T restricted f^#
    [B(y,rho) ^ Omega]) <= [f# ||T restricted f^# Omega||] B(y,rho)",
    Federer 4.3.2 (2), p. 438, from "T restricted f^# [B(y,rho) ^
    Omega] = (T restricted f^# Omega) restricted f^-1 B(y,rho)" and
    M(S restricted A) = ||S||(A), 4.1.7, p. 358.  Supporting lemma (it
    is an equality). *)
Lemma slice_ball_contraction_mass (y:Y) (r:R):
  M k (contraction T hT (@map_slice_ball_form R h2 n y r))=nu (ball y r).
Proof.
have hE:@map_slice_ball_form R h2 n y r=
    PhiOmega (@slice_indicator R n (ball y r)).
  apply:funext=>z.
  rewrite /map_slice_ball_form /slice_scalar_volume_form /slice_indicator.
  by destruct (pselect (ball y r z));rewrite ?scale1r ?scale0r.
have hB:borel_set (ball y r).
  apply:closed_borel_set.
  exact:(@metric_closed_ball_closed R [the metricType R of YT] y r).
have hA:=slice_preimage_measurable hLocal hS hB.
rewrite hE (slice_indicator_restriction hLeast hR hFlat hFin hA hB).
by rewrite current_measurable_restriction_mass.
Qed.

(** Source for [slice_quotient_image_mass]: M(T restricted f^# [B(y,
    rho) ^ Omega]/[alpha(n) rho^n]) = [f# ||T restricted f^# Omega||]
    B(y,rho)/[alpha(n) rho^n], Federer 4.3.2 (2), p. 438, with the
    quotient of 4.3.1, p. 437.  Supporting lemma. *)
Lemma slice_quotient_image_mass (y:Y) (r:R):0<r->
  M k (quotient T hT y r)=((alpha*r^+n)^-1*fine (nu (ball y r)))%:E.
Proof.
move=>hr.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N k U hU S hS)).
have hPm:=@measure_pushforward_is_measure R UT YT fT _ hm.
have hFinB:(nu (ball y r)< +oo)%E.
  apply:(le_lt_trans (@measure_mono R YT _ hPm _ setT (@subsetT _ _))).
  rewrite slice_image_variation_total;exact:slice_volume_contraction_finite.
have hA:0<alpha*r^+n.
  by rewrite mulr_gt0// ?exprn_gt0//;exact:(euclidean_unit_ball_volumeE R n).2.
rewrite /map_slice_ball_quotient current_finite_mass_homogeneous;
  last by rewrite slice_ball_contraction_mass.
rewrite slice_ball_contraction_mass gtr0_norm ?invr_gt0//.
have h0:(0<=nu (ball y r))%E:=measure_nonnegative hPm _.
by rewrite -{1}(@fineK _ (nu (ball y r))) ?ge0_fin_numE.
Qed.

(** Source for [slice_mass_image_density]: "M<T,f,y> <= Theta^n(f#
    ||T restricted f^# Omega||, y)" for L^n almost all y, Federer 4.3.2
    (2), p. 439, by the lower semicontinuity of M (4.1.7, p. 358) and
    2.9.5: for L^n almost all y the slice <T,f,y> exists, the derivate
    Theta^n(nu,y) = D(nu,L^n,y) has a finite value t and M<T,f,y> <= t.
    Supporting theorem. *)
Theorem slice_mass_image_density:
  measure_almost_everywhere Leb [set y|exists t:R,0<=t /\
    partial_function_graph (measure_derivate nu Leb Vr) y t%:E /\
    slice_at T hT y (slice T hT y) /\ (M k (slice T hT y)<=t%:E)%E].
Proof.
have hNu:=slice_image_variation_derivation.
have hFinNu:(nu setT< +oo)%E.
  rewrite slice_image_variation_total;exact:slice_volume_contraction_finite.
have hAE:=measure_almost_everywhere_and hLeb
  (map_slice_density_radial_limit hNu hFinNu)
  (map_slice_exists_almost hLocal hT).
apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y [[t [ht [hG hLim]]] hS'].
exists t;do 3!split=>//.
apply:(slice_mass_radial_bound hS' _ hLim)=>r hr.
by rewrite slice_quotient_image_mass// mulrC.
Qed.

(** Source for [slice_mass_upper_integral_image]: "integral^* |Phi(y)|
    M<T,f,y> dL^n y <= integral |Phi(y)| Theta^n(f# ||T restricted f^#
    Omega||, y) dL^n y <= integral |Phi| d f# ||T restricted f^#
    Omega||", Federer 4.3.2 (2), p. 439, by 2.9.7, for Phi = 1: the
    upper integral (2.4.2) of M<T,f,y> is at most M(T restricted f^#
    Omega).  Supporting theorem. *)
Theorem slice_mass_upper_integral_image:
  (measure_upper_integral Leb
    (partial_function_total (fun y:YT=>M k (slice T hT y)))<=M k S)%E.
Proof.
have hNu:=slice_image_variation_derivation.
have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
have hLm:=derivation_measure_law (derivation_context_measure hCtx).
have[_ hInt]:=federer_2_9_7 hCtx hNu (measure_measurable_whole hLm).
pose D:=measure_derivate nu Leb Vr.
pose Dz:=partial_function_zero_extension (0:extended_real_line R) setT D.
have hUc:=measure_upper_integral_unique hInt.2.1
  (measure_upper_integral_specification Leb Dz).
have hLe:measure_almost_everywhere Leb (partial_extended_le_locus
    (partial_function_total (fun y:YT=>M k (slice T hT y))) Dz).
  apply:(measure_almost_everywhere_mono hLeb _ slice_mass_image_density).
  move=>y [t [_ [hGraph [_ hM]]]].
  exists (M k (slice T hT y)),t%:E;split=>//;split=>//.
  by apply/partial_function_zero_extension_on.
apply:(le_trans (measure_upper_integral_monotone hLm hLe)).
rewrite -hUc -slice_image_variation_total.
exact:(measure_continuous_part_le hLm (derivation_measure_borel_regular hNu)).
Qed.

End SliceImageMass.
