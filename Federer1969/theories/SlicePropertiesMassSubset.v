(** Federer (1969), 4.3.2 (2), pp. 438-439: the integral of the masses
    of the slices over a set.

    "integral^* |Phi(y)| M<T,f,y> dL^n y <= integral |Phi(y)|
    Theta^n(f# ||T restricted f^# Omega||, y) dL^n y <= integral |Phi|
    d f# ||T restricted f^# Omega|| ... <= [Lip(f|K)]^n ||T|| (|Phi| o
    f)", Federer 4.3.2 (2), pp. 438-439, by 2.9.7 and 2.4.18.  This file
    proves the case Phi = the characteristic function of an L^n
    measurable set B: integral^*_B M<T,f,y> dL^n y <= Lip(f|K)^n
    ||T||(f^-1 B), for T in F_(m,K)(U) with M(T) < infinity. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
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
  CurrentGlobalComassUP MapSliceCurrentLaws SlicePropertiesMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SlicePropertiesMassSubset.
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
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation UT:=(current_domain R N U).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation rep d:=(@is_integration_representable_current R h2 N d U hU).
Local Notation var d P hP:=(@NormalisedCurrent.measure R h2 N d U hU P hP).
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation quotient T hT y r:=
  (@map_slice_ball_quotient R h2 N n k U hU f hLocal T hT y r).
Local Notation slice_at T hT y Z:=
  (@is_map_slice_at R h2 N n k U hU f hLocal T hT y Z).
Local Notation slice T hT y:=(@map_slice R h2 N n k U hU f hLocal T hT y).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation alpha:=(euclidean_unit_ball_volume R n).
Local Notation ball y r:=(@metric_closed_ball R [the metricType R of YT] y r).
Local Notation Vr:=(@centered_closed_ball_relation R [the metricType R of YT]).
Local Notation fT:=(fun x:UT=>(f (set_val x):YT)).

Variable K:smooth_compact_set hNX U.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).


(** Source for [slice_zero_variation]: ||0|| = 0, Federer 4.1.7,
    p. 358; used for f# ||T|| in 4.3.2, p. 439.  Supporting lemma. *)
Lemma slice_zero_variation d (h0:rep d 0) (A:set UT):var d 0 h0 A=0%E.
Proof.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N d U hU 0 h0)).
apply:le_anti;rewrite (measure_nonnegative hm) andbT.
apply:(le_trans (@measure_mono R UT _ hm _ setT (@subsetT _ _))).
rewrite -(@current_represented_mass_total R h2 N d U hU 0 h0).
by rewrite (@current_mass_zero R h2 N d U hU).
Qed.

(** Source for [federer_4_3_2_2_upper_integral]: "integral^* |Phi(y)|
    M<T,f,y> dL^n y <= ... <= [Lip(f|K)]^n ||T|| (|Phi| o f)", Federer
    4.3.2 (2), pp. 438-439, for Phi the characteristic function of an
    L^n measurable set B: the upper integral (2.4.2) over B of
    M<T,f,y> is at most Lip(f|K)^n ||T||(f^-1 B).  Proof: M<T,f,y> <=
    Lip(f|K)^n Theta^n(f# ||T||, y) for L^n almost all y and
    integral_B Theta^n(f# ||T||, y) dL^n y <= f# ||T|| (B) (2.9.7). *)
Theorem federer_4_3_2_2_upper_integral (T:C (k+n)) (hFlat:FlatK (k+n) T)
    (hFin:(M (k+n) T< +oo)%E) (hR:rep (k+n) T) (hT:flat (k+n) T)
    (B:set YT):
  measure_measurable Leb B->
  (measure_subset_upper_integral Leb B
    (partial_function_total (fun y:YT=>M k (slice T hT y)))<=
  (L^+n)%:E*var (k+n) T hR (fT @^-1` B))%E.
Proof.
move=>hB.
have h0fin:(M (k+n).+1 0< +oo)%E.
  by rewrite (@current_mass_zero R h2 N (k+n).+1 U hU);exact:ltry.
have h0:=@current_finite_mass_representation R h2 N (k+n).+1 U hU _ h0fin.
pose mu:=map_slice_density_measure f hR h0.
have hSuppR:=@flat_current_supported_support R h2 N (k+n) U hU K _ hFlat.
have hMu:=@map_slice_density_measure_derivation R h2 N n k U hU f hLocal K _
  hR _ h0 hSuppR (@current_support_zero_subset R h2 N (k+n).+1 U hU K) hFin
  h0fin.
have hmuE:forall A,mu A=var (k+n) T hR (fT @^-1` A).
  by move=>A;rewrite /mu /map_slice_density_measure slice_zero_variation adde0.
have hTot:mu setT=M (k+n) T.
  by rewrite hmuE preimage_setT -current_represented_mass_total.
have hFinMu:(mu setT< +oo)%E by rewrite hTot.
have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
have hLm:=derivation_measure_law (derivation_context_measure hCtx).
have hm:=derivation_measure_law hMu.
have hL0:0<=L^+n:=exprn_ge0 _ (least_metric_lipschitz_bound hLeast).1.
have hAE:measure_almost_everywhere Leb [set y|exists t:R,0<=t /\
    partial_function_graph (measure_derivate mu Leb Vr) y t%:E /\
    (M k (slice T hT y)<=(L^+n*t)%:E)%E].
  apply:(measure_almost_everywhere_mono hLeb _
    (measure_almost_everywhere_and hLeb
    (map_slice_density_radial_limit hMu hFinMu)
    (map_slice_exists_almost hLocal hT))).
  move=>y [[t [ht [hG hLim]]] hS].
  exists t;do 2!split=>//.
  apply:(slice_mass_radial_bound
    (Q:=fun r=>@map_slice_ball_quotient R h2 N n k U hU f hLocal T hT y r)
    hS _ (slice_radial_limit_scale (L^+n) hLim)).
  move=>r hr.
  apply:(le_trans (slice_quotient_mass_bound hLocal hLeast hFlat hFin hR hT
    y hr)).
  have hA:0<alpha*r^+n.
    rewrite mulr_gt0// ?exprn_gt0//.
    exact:(euclidean_unit_ball_volumeE R n).2.
  rewrite /mu /map_slice_density_measure slice_zero_variation adde0.
  rewrite (@map_slice_variation_preimage_finite R h2 N n U hU f
    (k+n) T hR _ hFin) /= lee_fin mulrCA;apply:ler_wpM2l=>//.
  by rewrite mulrC.
have[_ hInt]:=federer_2_9_7 hCtx hMu hB.
pose c:=measure_continuous_part mu Leb B.
have hc:(c<=mu B)%E.
  exact:(measure_continuous_part_le hLm (derivation_measure_borel_regular hMu)).
pose D:=measure_derivate mu Leb Vr.
pose Dz:=partial_function_zero_extension (0:extended_real_line R) B D.
have hUc:c=measure_upper_integral Leb Dz:=measure_upper_integral_unique
  hInt.2.1 (measure_upper_integral_specification Leb Dz).
have hFinB:(mu B< +oo)%E.
  apply:(le_lt_trans _ hFinMu);exact:(measure_mono hm (@subsetT _ B)).
pose m:=fine (mu B).
have h0B:(0<=mu B)%E:=measure_nonnegative hm B.
have hmE:mu B=m%:E by rewrite /m fineK// ge0_fin_numE.
have hm0:0<=m by rewrite /m fine_ge0.
rewrite -hmuE hmE -EFinM.
apply/lee_addgt0Pr=>e he.
pose s:=L^+n+e/(m+1).
have hm1:0<m+1 by rewrite ltr_pwDr.
have hem:0<e/(m+1) by rewrite divr_gt0.
have hs:0<s by rewrite /s ltr_pwDr.
have hScale:=measure_upper_integral_positive_scale hLm Dz hs.
have hLe:measure_almost_everywhere Leb
    (partial_extended_le_locus (partial_function_zero_extension
      (0:extended_real_line R) B
      (partial_function_total (fun y:YT=>M k (slice T hT y))))
    (partial_extended_function_scale s Dz)).
  apply:(measure_almost_everywhere_mono hLeb _ hAE).
  move=>y [t [ht [hGraph hM]]].
  case:(pselect (B y))=>hy.
    exists (M k (slice T hT y)),(s%:E*t%:E)%E.
    split;first by apply/partial_function_zero_extension_on.
    split.
      exists t%:E;split=>//.
      by apply/partial_function_zero_extension_on.
    apply:(le_trans hM);rewrite -EFinM lee_fin.
    by apply:ler_wpM2r=>//;rewrite /s lerDl ltW.
  exists 0%E,(s%:E*0)%E.
  split;first by apply/partial_function_zero_extension_off.
  split;last by rewrite mule0.
  exists 0%E;split=>//.
  by apply/partial_function_zero_extension_off.
apply:(le_trans (measure_upper_integral_monotone hLm hLe)).
rewrite hScale -hUc.
have hs0:(0<=s%:E)%E by rewrite lee_fin ltW.
apply:(le_trans (lee_wpmul2l hs0 hc)).
rewrite hmE -EFinM -EFinD lee_fin /s mulrDl lerD2l.
rewrite mulrAC ler_pdivrMr// ler_pM2l//.
by rewrite lerDl.
Qed.

End SlicePropertiesMassSubset.
