(** Federer (1969), 4.3.2 (2), p. 439, fourth conclusion:

      "moreover integral ||<T,f,y>|| (v) dL^n y = ||T restricted f^#
      Omega|| (v) for every bounded real valued Baire function v on U".

    Here ||Z|| (v) is the integral (2.4.2, p. 81) of v with respect to
    the variation measure ||Z|| of 4.1.7, p. 358, written as the upper
    integral, which is shown to be an integral.  ||<T,f,y>|| is
    slice_finite_variation <T,f,y>: the variation measure whenever
    M<T,f,y> < infinity, which holds for L^n almost all y; and
    slice_finite_variation (T restricted f^# Omega) = ||T restricted
    f^# Omega||.

    Route (divergence; Federer: "in case 0 <= v in D^0(U) through
    replacement of T by T restricted v, then in general through
    linearity and approximation").  The case of characteristic
    functions of Borel sets is SlicePropertiesVariationSets.v.  The
    class of functions satisfying the identity is linear and closed
    under the uniform limits of the greedy dyadic step functions of
    v + b (b >= sup |v|) used for the first conclusion of (2)
    (SlicePropertiesVariationKernel.v); the step functions are linear
    combinations of characteristic functions of Borel sets, because v
    is a Baire function (2.2.15, p. 71; Borel sets of U have Baire
    characteristic functions). *)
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
  SlicePropertiesMassSubset.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceVariationFunctions.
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
Local Notation inv g:=(slice_kernel_inv Leb (fun y:YT=>sv (slice T hT y))
  (sv S) g).

(** Source for [slice_shift_integral]: integral (Psi - b) dnu =
    integral Psi dnu - b nu(Z) for a finite measure nu, Federer 2.4.4,
    p. 82, as used for v = (v + b) - b in 4.3.2 (2), p. 439.
    Supporting lemma. *)
Lemma slice_shift_integral (Z:choiceType) (nu:set Z->\bar R)
    (Psi:Z->R) (b a:R):
  is_measure nu->(nu setT< +oo)%E->is_measure_integral nu (rt Psi) a%:E->
  is_measure_integral nu (rt (fun z=>Psi z-b)) (a-b*fine (nu setT))%:E.
Proof.
move=>hnu hnf hI.
have:=real_total_integral_add hnu hI
  (real_total_integral_scale hnu (-b) (slice_rt_one hnu hnf)).
have->:(fun z=>Psi z+(-b*1)) = (fun z=>Psi z-b).
  by apply:funext=>z;rewrite mulr1.
by rewrite mulNr.
Qed.

(** Source for [slice_finite_variation_measure]: ||P|| is a measure,
    and so is the zero function (= ||0||), Federer 4.1.7, p. 358, as
    used in 4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_finite_variation_measure d (P:C d):is_measure (sv P).
Proof.
rewrite /slice_finite_variation;case:pselect=>[hF|_].
  exact:slice_variation_measure.
have h0fin:(M d 0< +oo)%E.
  by rewrite (@current_mass_zero R h2 N d U hU);exact:ltry.
have h0:=current_finite_mass_representation h0fin.
have->:(fun _:set UT=>0%E)=var d 0 h0.
  by apply:funext=>A;rewrite slice_zero_variation.
exact:slice_variation_measure.
Qed.

(** Source for [slice_finite_variation_borel]: Borel subsets of U are
    ||P|| measurable, Federer 4.1.7, p. 358, and 2.2.5, p. 61, as used
    in 4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_finite_variation_borel d (P:C d) (A:set UT):
  borel_set A->measure_measurable (sv P) A.
Proof.
move=>hA;rewrite /slice_finite_variation;case:pselect=>[hF|_].
  exact:map_slice_variation_borel_measurable.
by move=>B;rewrite adde0.
Qed.

Variable hS:rep k S.

(** Source for [slice_variation_kernel_indicator]: the characteristic
    function of a Borel subset A of U satisfies the fourth conclusion
    of Federer 4.3.2 (2), p. 439 (SlicePropertiesVariationSets.v).
    Supporting lemma. *)
Lemma slice_variation_kernel_indicator (A:set UT) (chi:UT->R):borel_set A->
  is_characteristic_function A chi->inv chi.
Proof.
move=>hA hc.
have hSF:(M k S< +oo)%E:=
  slice_volume_contraction_finite hLocal hLeast hFlat hFin hT.
have hfin y:(sv (slice T hT y) A< +oo)%E.
  apply:(le_lt_trans _ (slice_finite_variation_finite (slice T hT y))).
  exact:(slice_finite_variation_mono _ (@subsetT _ A)).
apply:(slice_kernel_inv_indicator
  (fun y=>slice_finite_variation_measure (slice T hT y))
  (slice_finite_variation_measure S) hc).
- by move=>y;exact:slice_finite_variation_borel.
- exact:slice_finite_variation_borel.
- exact:hfin.
- apply:(le_lt_trans _ (slice_finite_variation_finite S)).
  exact:(slice_finite_variation_mono _ (@subsetT _ A)).
- rewrite (slice_finite_variation_value hS A hSF).
  exact:(slice_variation_borel_integral hLeast hR hFlat hFin hS hA).
Qed.

(** Source for [slice_variation_kernel_greedy]: the greedy dyadic step
    functions G_m of v + b (slice_greedy, Federer 2.3.3, p. 72) are
    Baire functions on U and satisfy the fourth conclusion of Federer
    4.3.2 (2), p. 439 ("linearity"): G_(m+1) = G_m + c_(m+1) 1_D with
    D = {c_(m+1) <= v + b - G_m} a Borel set.  Supporting lemma. *)
Lemma slice_variation_kernel_greedy (v:UT->R) (b:R) j:
  @is_baire_function R UT (real_line_metric R)
    (fun x:UT=>(v x:real_line_metric R))->
  @is_baire_function R UT (real_line_metric R)
    (fun x:UT=>(slice_greedy (fun x=>v x+b) (b+b) j x:real_line_metric R))
  /\ inv (slice_greedy (fun x=>v x+b) (b+b) j).
Proof.
move=>hv.
set G:=slice_greedy (fun x:UT=>v x+b) (b+b).
have hOne:inv (fun _:UT=>1).
  apply:(slice_variation_kernel_indicator (A:=setT)).
    exact:(open_borel_set (@openT UT)).
  by split=>// x hx;case:(hx I).
elim:j=>[|j [ihB ihI]].
  have->:G 0%N=fun x=>-1*1+1 by apply:funext=>x;rewrite mulN1r addNr.
  split;first exact:baire_real_constant.
  exact:(slice_kernel_inv_linear hLeb
    (fun y=>slice_finite_variation_measure (slice T hT y))
    (slice_finite_variation_measure S) (-1) hOne hOne).
pose d:=slice_greedy_scale (b+b) j.+1.
pose D:=[set x:UT|d<=v x+b-G j x].
have hDB:borel_set D.
  have hF:@is_baire_function R UT (real_line_metric R)
      (fun x:UT=>(v x+b-G j x:real_line_metric R)).
    have->:(fun x:UT=>(v x+b-G j x:real_line_metric R))=
        (fun x=>(v x+b)+(-1)*G j x).
      by apply:funext=>x;rewrite mulN1r.
    exact:(baire_real_add (baire_real_add hv (baire_real_constant UT b))
      (baire_real_scale (-1) ihB)).
  have->:D=(fun x:UT=>(v x+b-G j x:real_line_metric R)) @^-1`
      [set t|d<=t] by [].
  exact:(borel_function_preimage (baire_function_borel hF)
    (@closed_borel_set (real_line_metric R) _ (@closed_ge R d))).
pose chi:=fun x:UT=>if pselect (D x) then 1 else 0:R.
have hc:is_characteristic_function D chi.
  split=>x hx;rewrite /chi.
  - by case:(pselect (D x))=>// hn;case:(hn hx).
  - by case:(pselect (D x))=>// hn;case:(hx hn).
have hcB:@is_baire_function R UT (real_line_metric R)
    (fun x:UT=>(chi x:real_line_metric R)).
  exact:(@borel_characteristic_baire R (metric_subset (U:set XT)) D chi hDB hc).
have->:G j.+1=fun x=>d*chi x+G j x.
  by apply:funext=>x;rewrite /G /= addrC.
split;first exact:(baire_real_add (baire_real_scale d hcB) ihB).
exact:(slice_kernel_inv_linear hLeb
  (fun y=>slice_finite_variation_measure (slice T hT y))
  (slice_finite_variation_measure S) d
  (slice_variation_kernel_indicator hDB hc) ihI).
Qed.
End SliceVariationFunctions.
