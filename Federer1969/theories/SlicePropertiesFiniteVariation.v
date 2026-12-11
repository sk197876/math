(** Federer (1969), 4.3.2 (2), p. 439, fourth conclusion: the
    variation measures ||<T,f,y>|| and their elementary laws.

    slice_finite_variation P is the variation measure ||P|| of 4.1.7,
    p. 358, when M(P) < infinity, and 0 otherwise; for the slices
    <T,f,y> this is ||<T,f,y>|| for L^n almost all y, by the second
    conclusion of 4.3.2 (2).  The file records the measure laws used
    for the fourth conclusion of (2): nonnegativity, monotonicity,
    finiteness, additivity on Borel sets, ||P||(W) = M_W(P|W) for open
    W (4.1.7), and the description of the relatively open subsets of
    U.  Supporting file. *)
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
  NormBoundedLinearTopology
  CurrentSupportMapTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceFiniteVariation.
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

(** Source for [slice_finite_variation]: the variation measure ||P||
    of 4.1.7, p. 358, of a current P with M(P) < infinity (then P is
    representable by integration), and 0 if M(P) = infinity; used for
    ||<T,f,y>|| in Federer 4.3.2 (2), p. 439, where M<T,f,y> <
    infinity for L^n almost all y.  Definition. *)
Definition slice_finite_variation d (P:C d) (A:set UT) : \bar R :=
  if pselect (M d P< +oo)%E is left hF then
    var d P (@current_finite_mass_representation R h2 N d U hU P hF) A
  else 0%E.

(** Source for [slice_variation_measure]: ||P|| is a measure, Federer
    4.1.7, p. 358 (Radon measure of 4.1.5).  Supporting lemma for
    4.3.2 (2), p. 439. *)
Lemma slice_variation_measure d (P:C d) (hP:rep d P):is_measure (var d P hP).
Proof.
exact:(distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N d U hU P hP))).
Qed.

(** Source for [slice_variation_split]: Borel subsets A of U are ||P||
    measurable, so ||P||(A) + ||P||(U ~ A) = ||P||(U), Federer 4.1.7,
    p. 358, 2.2.5, p. 61, and 2.1.2, p. 54; used in 4.3.2 (2),
    p. 439.  Supporting lemma. *)
Lemma slice_variation_split d (P:C d) (hP:rep d P) (A:set UT):
  borel_set A->(var d P hP A+var d P hP (~`A)=var d P hP setT)%E.
Proof.
move=>hA;have hM:=map_slice_variation_borel_measurable hP hA.
by rewrite (hM setT) setTI setTD.
Qed.

(** Source for [slice_finite_variation_value]: if M(P) < infinity,
    then slice_finite_variation P is ||P||, Federer 4.1.7, p. 358, as
    used in 4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_finite_variation_value d (P:C d) (hP:rep d P) (A:set UT):
  (M d P< +oo)%E->slice_finite_variation P A=var d P hP A.
Proof.
move=>hF;rewrite /slice_finite_variation;case:pselect=>[hF'|/(_ hF)//].
by rewrite (current_variation_current_congruence
  (current_finite_mass_representation hF') hP (erefl P)).
Qed.

(** Source for [slice_finite_variation_ge0]: ||P|| >= 0, Federer
    4.1.7, p. 358, as used in 4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_finite_variation_ge0 d (P:C d) (A:set UT):
  (0<=slice_finite_variation P A)%E.
Proof.
rewrite /slice_finite_variation;case:pselect=>// hF.
exact:(measure_nonnegative (slice_variation_measure _)).
Qed.

(** Source for [slice_finite_variation_mono]: ||P|| is monotone,
    Federer 4.1.7, p. 358, and 2.1.2, p. 54, as used in 4.3.2 (2),
    p. 439.  Supporting lemma. *)
Lemma slice_finite_variation_mono d (P:C d) (A B:set UT):
  A `<=` B->(slice_finite_variation P A<=slice_finite_variation P B)%E.
Proof.
move=>hAB;rewrite /slice_finite_variation;case:pselect=>// hF.
exact:(measure_mono (slice_variation_measure _) hAB).
Qed.

(** Source for [slice_finite_variation_finite]: ||P||(U) = M(P) <
    infinity, Federer 4.1.7, p. 358, as used in 4.3.2 (2), p. 439.
    Supporting lemma. *)
Lemma slice_finite_variation_finite d (P:C d):
  (slice_finite_variation P setT< +oo)%E.
Proof.
rewrite /slice_finite_variation;case:pselect=>[hF|_];last exact:ltry.
by rewrite -current_represented_mass_total.
Qed.

(** Source for [slice_finite_variation_split]: ||P||(A) + ||P||(U ~
    A) = ||P||(U) for Borel subsets A of U, Federer 4.1.7, p. 358, as
    used in 4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_finite_variation_split d (P:C d) (A:set UT):borel_set A->
  (slice_finite_variation P A+slice_finite_variation P (~`A)=
    slice_finite_variation P setT)%E.
Proof.
move=>hA;rewrite /slice_finite_variation;case:pselect=>[hF|_].
  exact:slice_variation_split.
by rewrite adde0.
Qed.

(** Source for [slice_finite_variation_restriction]: ||P||(W) =
    M_W(P restricted to W) for open W, Federer 4.1.7, p. 358, as used
    for ||<T,f,y>||(W) in 4.3.2 (2), p. 439.  Supporting lemma (an
    inequality, since slice_finite_variation P = 0 if M(P) =
    infinity). *)
Lemma slice_finite_variation_restriction d (P:C d) (W:set X)
    (hW:forall x,W x->norm_domain_interior NX W x) (hWU:W `<=` U):
  (slice_finite_variation P [set x:UT|W (set_val x)]<=
    MW W hW d (res W hW hWU d P))%E.
Proof.
rewrite /slice_finite_variation;case:pselect=>[hF|_].
  by rewrite (current_variation_open_restriction_mass hW hWU
    (current_finite_mass_representation hF)) lexx.
exact:current_mass_nonnegative.
Qed.

(** Source for [slice_open_subspace]: every relatively open subset V
    of the open set U is {x : x in W} for an open subset W of U (here
    W = V itself, viewed in R^N), Federer 4.1.7, p. 358 (||T||(W) for
    open W).  Supporting lemma for 4.3.2 (2), p. 439. *)
Lemma slice_open_subspace (V:set UT):open V->
  exists W:set X,exists hW:(forall x,W x->norm_domain_interior NX W x),
  exists hWU:W `<=` U,[set x:UT|W (set_val x)]=V.
Proof.
move=>hV.
have hOU:@open XT U.
  rewrite openE=>x hx.
  exact:((norm_domain_interior_neighbourhood hNX U x).1 (hU hx)).
have hOW:=open_subspace_open_image hOU hV.
pose W:set X:=set_val @` V.
have hW:forall x,W x->norm_domain_interior NX W x.
  move=>x hx;apply:(norm_domain_interior_neighbourhood hNX W x).2.
  by move:hOW;rewrite openE;apply.
have hWU:W `<=` U by move=>x [z _ <-];exact:set_valP.
exists W,hW,hWU.
apply/seteqP;split=>x.
  by move=>[z hz /val_inj hzx];rewrite -hzx.
by move=>hx;exists x.
Qed.

(** Source for [slice_variation_upper_mono]: monotonicity of the
    upper integral, Federer 2.4.2, p. 81, as used in 4.3.2 (2),
    p. 439.  Supporting lemma. *)
Lemma slice_variation_upper_mono (g h:YT->\bar R):(forall y,g y<=h y)%E->
  (measure_upper_integral Leb (partial_function_total g)<=
    measure_upper_integral Leb (partial_function_total h))%E.
Proof.
move=>hgh;apply:(measure_upper_integral_monotone hLeb).
apply:(measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_true hLeb))=>y _.
exists (g y),(h y);split;first by [].
by split;[|exact:hgh].
Qed.

End SliceFiniteVariation.
