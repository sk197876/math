(** Federer (1969), 4.3.2 (2), p. 439, fourth conclusion: the bound
    for open sets.

    "moreover integral ||<T,f,y>|| (v) dL^n y = ||T restricted f^#
    Omega|| (v) for every bounded real valued Baire function v on U".
    This file proves the upper bound for the characteristic function of
    an open subset W of U:

      integral^* ||<T,f,y>|| (W) dL^n y <= ||T restricted f^# Omega|| (W).

    Route (divergence; Federer replaces T by T restricted v for 0 <= v
    in D^0(U)).  With S = T restricted f^# Omega and nu_W = f#
    (||S|| restricted W), the argument of 4.3.2 (2), pp. 438-439, for
    the second conclusion is repeated on W: ||<T,f,y>||(W) is the mass
    of the restriction of <T,f,y> to the open set W (4.1.7, p. 358),
    the restrictions to W of the quotients T restricted f^# [B(y,rho)
    ^ Omega]/[alpha(n) rho^n] converge to that of <T,f,y> (4.3.1,
    p. 437), their masses are nu_W B(y,rho)/[alpha(n) rho^n], and 2.9.7
    bounds the upper integral of Theta^n(nu_W, .) by nu_W(R^n) =
    ||S||(W). *)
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
  NormBoundedLinearTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceOpenVariation.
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
Variable W:set X.
Hypothesis hW:forall x,W x->norm_domain_interior NX W x.
Hypothesis hWU:W `<=` U.
Local Notation WT:=([set x:UT|W (set_val x)]).
Local Notation MW d:=(@CurrentMass.value R h2 N d W hW).
Local Notation DW d:=(@current_test_space R h2 N W hW d).
Local Notation valueW d:=(@current_value R h2 N W hW d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation res d P:=(@current_open_restriction R h2 N d W U hW hU hWU P).
Local Notation ext d psi:=
  (@current_open_test_extension R h2 N d W U hW hU hWU psi).

(** Source for [slice_density_upper_bound]: "integral^* ... dL^n y <=
    integral ... Theta^n(f# ||T restricted f^# Omega||, y) dL^n y <=
    ... f# ||T restricted f^# Omega|| ... by virtue of 2.9.7",
    Federer 4.3.2 (2), p. 439: if F(y) <= D(nu, L^n, y) for L^n almost
    all y, then the upper integral of F is at most nu(R^n).
    Supporting lemma (abstract form of the step in
    slice_mass_upper_integral_image). *)
Lemma slice_density_upper_bound (nu:set YT->\bar R) (F:YT->\bar R):
  @is_derivation_measure R [the metricType R of YT] nu->
  measure_almost_everywhere Leb [set y|exists t:R,
    partial_function_graph (measure_derivate nu Leb Vr) y t%:E /\
    (F y<=t%:E)%E]->
  (measure_upper_integral Leb (partial_function_total F)<=nu setT)%E.
Proof.
move=>hNu hAE.
have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
have hLm:=derivation_measure_law (derivation_context_measure hCtx).
have[_ hInt]:=federer_2_9_7 hCtx hNu (measure_measurable_whole hLm).
pose D:=measure_derivate nu Leb Vr.
pose Dz:=partial_function_zero_extension (0:extended_real_line R) setT D.
have hUc:=measure_upper_integral_unique hInt.2.1
  (measure_upper_integral_specification Leb Dz).
have hLe:measure_almost_everywhere Leb (partial_extended_le_locus
    (partial_function_total F) Dz).
  apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y [t [hGraph hF]].
  exists (F y),t%:E;split=>//;split=>//.
  by apply/partial_function_zero_extension_on.
apply:(le_trans (measure_upper_integral_monotone hLm hLe)).
rewrite -hUc.
exact:(measure_continuous_part_le hLm (derivation_measure_borel_regular hNu)).
Qed.

(** Source for [slice_open_domain_open]: an open subset W of U is open
    in the relative topology of U, Federer 4.1.7, p. 358 (||T|| (W)
    for open W), as used in 4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_open_domain_open:open WT.
Proof.
have hO:@open XT W.
  rewrite openE=>x hx.
  exact:((norm_domain_interior_neighbourhood hNX W x).1 (hW hx)).
by exists W.
Qed.

(** Source for [slice_open_domain_measurable]: an open subset W of U
    is ||P|| measurable, Federer 4.1.7, p. 358, and 2.2.5, p. 61, as
    used in 4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_open_domain_measurable d (P:C d) (hP:rep d P):
  measure_measurable (var d P hP) WT.
Proof.
apply:map_slice_variation_borel_measurable.
exact:(open_borel_set slice_open_domain_open).
Qed.

Local Notation hWm:=(slice_open_domain_measurable hS).
Local Notation SW:=
  (@current_measurable_restriction R h2 N k U hU S hS WT hWm).
Local Notation hSW:=
  (@current_measurable_restriction_representable R h2 N k U hU S hS WT hWm).
Local Notation nuW:=(measure_pushforward fT (var k SW hSW)).

(** Source for [slice_open_measure_preimage]: f# (||S|| restricted W)
    (B) = ||S|| (W cap f^-1 B), Federer 2.1.2, p. 54, and 4.1.7,
    p. 358, for S = T restricted f^# Omega in 4.3.2 (2), p. 439.
    Supporting lemma. *)
Lemma slice_open_measure_preimage (B:set YT):
  nuW B=mu (WT `&` (fT @^-1` B)).
Proof.
by rewrite /measure_pushforward (current_measurable_restriction_variation hSW).
Qed.

(** Source for [slice_open_measure_total]: f# (||S|| restricted W)
    (R^n) = ||S|| (W), Federer 2.1.2, p. 54, as used in 4.3.2 (2),
    p. 439.  Supporting lemma. *)
Lemma slice_open_measure_total:nuW setT=mu WT.
Proof. by rewrite slice_open_measure_preimage preimage_setT setIT. Qed.

(** Source for [slice_open_measure_finite]: ||S|| (W) <= M(S) <
    infinity, Federer 4.1.7, p. 358, and 4.3.1, p. 436, as used in
    4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_open_measure_finite:(nuW setT< +oo)%E.
Proof.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N k U hU S hS)).
rewrite slice_open_measure_total.
apply:(le_lt_trans (@measure_mono R UT _ hm _ setT (@subsetT _ _))).
rewrite -current_represented_mass_total.
exact:(slice_volume_contraction_finite hLocal hLeast hFlat hFin hT).
Qed.

(** Source for [slice_open_measure_derivation]: f# (||S|| restricted
    W) is a finite Borel regular measure over R^n, so that 2.9.5-2.9.7
    apply to it, Federer 4.3.2 (2), p. 439 ("by virtue of 2.9.7").
    Supporting lemma. *)
Lemma slice_open_measure_derivation:
  @is_derivation_measure R [the metricType R of YT] nuW.
Proof.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N k U hU SW hSW)).
have hPm:=@measure_pushforward_is_measure R UT YT fT _ hm.
have hFinW:(M k SW< +oo)%E.
  rewrite current_measurable_restriction_mass -slice_open_measure_total.
  exact:slice_open_measure_finite.
constructor=>//.
  apply:(map_slice_image_variation_borel_regular hLocal hSW _ hFinW).
  move=>x /current_measurable_restriction_support_subset hx.
  exact:(slice_volume_contraction_support hFlat hx).
move=>B _.
apply:(le_lt_trans (@measure_mono R YT _ hPm B setT (@subsetT _ _))).
exact:slice_open_measure_finite.
Qed.

(** Source for [slice_open_quotient_mass]: the restriction to W of
    T restricted f^# [B(y,rho) ^ Omega]/[alpha(n) rho^n] has mass
    nu_W B(y,rho)/[alpha(n) rho^n], Federer 4.3.2 (2), p. 438
    ("T restricted f^# [B(y,rho) ^ Omega] = (T restricted f^# Omega)
    restricted f^-1 B(y,rho)"), with 4.1.7, p. 358, for the open set
    W.  Supporting lemma. *)
Lemma slice_open_quotient_mass (y:Y) (r:R):0<r->
  MW k (res k (quotient T hT y r))=
    ((alpha*r^+n)^-1*fine (nuW (ball y r)))%:E.
Proof.
move=>hr.
have hE:@map_slice_ball_form R h2 n y r=
    PhiOmega (@slice_indicator R n (ball y r)).
  apply:funext=>z.
  rewrite /map_slice_ball_form /slice_scalar_volume_form /slice_indicator.
  by destruct (pselect (ball y r z));rewrite ?scale1r ?scale0r.
have hB:borel_set (ball y r).
  apply:closed_borel_set.
  exact:(@metric_closed_ball_closed R [the metricType R of YT] y r).
have hA:=slice_preimage_measurable hLocal hS hB.
pose SA:=@current_measurable_restriction R h2 N k U hU S hS _ hA.
have hSA:rep k SA:=
  @current_measurable_restriction_representable R h2 N k U hU S hS _ hA.
have hQ:quotient T hT y r=(alpha*r^+n)^-1*:SA.
  rewrite /map_slice_ball_quotient hE.
  by rewrite (slice_indicator_restriction hLeast hR hFlat hFin hA hB).
have hN:nuW (ball y r)=MW k (res k SA).
  rewrite (current_variation_open_restriction_mass hW hWU hSA).
  rewrite (current_measurable_restriction_variation hSA).
  by rewrite slice_open_measure_preimage /measure_restrict setIC.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N k U hU SW hSW)).
have hPm:=@measure_pushforward_is_measure R UT YT fT _ hm.
have hFinA:(MW k (res k SA)< +oo)%E.
  rewrite -hN.
  apply:(le_lt_trans (@measure_mono R YT _ hPm _ setT (@subsetT _ _))).
  exact:slice_open_measure_finite.
have h0:(0<=MW k (res k SA))%E by rewrite -hN;exact:measure_nonnegative.
have hA0:0<alpha*r^+n.
  by rewrite mulr_gt0// ?exprn_gt0//;exact:(euclidean_unit_ball_volumeE R n).2.
rewrite hQ linearZ /= (current_finite_mass_homogeneous _ hFinA) hN.
rewrite gtr0_norm ?invr_gt0//.
by rewrite -{1}(@fineK _ (MW k (res k SA))) ?ge0_fin_numE.
Qed.

(** Source for [slice_open_variation_density]: "||<T,f,y>|| (W) <=
    Theta^n(f# (||T restricted f^# Omega|| restricted W), y)" for L^n
    almost all y, the analogue on the open set W of "M<T,f,y> <=
    Theta^n(f# ||T restricted f^# Omega||, y)" in Federer 4.3.2 (2),
    p. 439, by the lower semicontinuity of M on W (4.1.7, p. 358) and
    the limit of 4.3.1, p. 437.  Supporting theorem; ||<T,f,y>|| (W)
    is the mass of the restriction of <T,f,y> to W. *)
Theorem slice_open_variation_density:
  measure_almost_everywhere Leb [set y|exists t:R,
    partial_function_graph (measure_derivate nuW Leb Vr) y t%:E /\
    (MW k (res k (slice T hT y))<=t%:E)%E].
Proof.
have hAE:=measure_almost_everywhere_and hLeb
  (map_slice_density_radial_limit slice_open_measure_derivation
    slice_open_measure_finite)
  (map_slice_exists_almost hLocal hT).
apply:(measure_almost_everywhere_mono hLeb _ hAE).
move=>y [[t [_ [hG hLim]]] hS'].
exists t;split=>//.
have hQ:forall psi:DW k,map_slice_radial_limit
    (fun r=>valueW k (res k (quotient T hT y r)) psi)
    (valueW k (res k (slice T hT y)) psi).
  move=>psi;rewrite current_open_restriction_evaluation.
  have->:(fun r=>valueW k (res k (quotient T hT y r)) psi)=
      (fun r=>value k (quotient T hT y r) (ext k psi)).
    by apply:funext=>r;rewrite current_open_restriction_evaluation.
  exact:hS'.
apply:(slice_mass_radial_bound hQ _ hLim)=>r hr.
by rewrite slice_open_quotient_mass// mulrC.
Qed.

(** Source for [slice_open_variation_upper_integral]: "integral^*
    ||<T,f,y>|| (W) dL^n y <= ||T restricted f^# Omega|| (W)" for
    open W, the analogue of "integral^* M<T,f,y> dL^n y <= M(T
    restricted f^# Omega)" in Federer 4.3.2 (2), p. 439, by 2.9.7.
    Supporting theorem for the fourth conclusion of (2). *)
Theorem slice_open_variation_upper_integral:
  (measure_upper_integral Leb (partial_function_total
    (fun y:YT=>MW k (res k (slice T hT y))))<=mu WT)%E.
Proof.
rewrite -slice_open_measure_total.
exact:(slice_density_upper_bound slice_open_measure_derivation
  slice_open_variation_density).
Qed.

End SliceOpenVariation.
