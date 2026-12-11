(** Federer (1969), 4.3.2, pp. 438-439: the mass of the slices.

    "M(T restricted f^# [B(y,rho) ^ Omega]) <= [f# ||T restricted f^#
    Omega||] B(y,rho) whenever y in R^n and 0 < rho < oo, hence for
    any Phi integral^* |Phi(y)| M<T,f,y> dL^n y <= integral |Phi(y)|
    Theta^n(f# ||T restricted f^# Omega||, y) dL^n y", Federer 4.3.2,
    pp. 438-439.  This file proves the estimates behind that passage
    for T in F_(m,K)(U) with M(T) < infinity:
    - the lower semicontinuity of M under the limit defining <T,f,y>
      (4.1.7, p. 358);
    - M(T restricted f^# [B(y,rho) ^ Omega]) <= Lip(f|K)^n
      ||T||(f^-1 B(y,rho)), from the estimate of 4.3.1, p. 436;
    - for L^n almost all y, <T,f,y> exists and M<T,f,y> <= Lip(f|K)^n
      Theta^n(f# ||T||, y) < infinity (2.9.5). *)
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
  CurrentGlobalComassUP MapSliceCurrentLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_radial_limit_scale]: lim_(rho -> 0+) c g(rho) =
    c lim_(rho -> 0+) g(rho), used for the factor Lip(f|K)^n in
    Federer 4.3.2, p. 439.  Supporting lemma. *)
Lemma slice_radial_limit_scale (R:realType) (g:R->R) (t c:R):
  map_slice_radial_limit g t->map_slice_radial_limit (fun r=>c*g r) (c*t).
Proof.
move=>hg e he.
have hc:0<`|c|+1 by rewrite ltr_pwDr// normr_ge0.
have[d [hd hD]]:=hg _ (divr_gt0 he hc).
exists d;split=>// r hr hrd.
rewrite -mulrBr normrM.
have h:=hD r hr hrd.
apply:(le_lt_trans (ler_wpM2l (normr_ge0 c) (ltW h))).
by rewrite mulrA ltr_pdivrMr// mulrDr mulr1 [e*_]mulrC ltrDl.
Qed.

Section SlicePropertiesMass.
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

(** Source for [slice_mass_radial_bound]: the lower semicontinuity of
    M (4.1.7, p. 358) under the limit <T,f,y>(psi) = lim_(rho -> 0+)
    [T restricted f^# [B(y,rho) ^ Omega]/[alpha(n) rho^n]](psi) of
    4.3.1, p. 437, used in Federer 4.3.2, p. 439: if Q_rho(psi) ->
    Z(psi) for every psi and M(Q_rho) <= g(rho) -> t, then M(Z) <= t.
    Supporting lemma. *)
Lemma slice_mass_radial_bound (Q:R->C k) (Z:C k) (g:R->R) (t:R):
  (forall psi:DT k,
    map_slice_radial_limit (fun r=>value k (Q r) psi) (value k Z psi))->
  (forall r,0<r->(M k (Q r)<=(g r)%:E)%E)->
  map_slice_radial_limit g t->(M k Z<=t%:E)%E.
Proof.
move=>hQ hM hg.
apply:(extended_supremum_least (@CurrentMass.laws R h2 N k U hU Z))=>z.
move=>[psi [hPsi <-]].
rewrite lee_fin;apply/ler_addgt0Pr=>e he.
have he2:0<e/2 by rewrite divr_gt0.
have[d1 [hd1 hD1]]:=hQ psi _ he2.
have[d2 [hd2 hD2]]:=hg _ he2.
pose r:=Order.min d1 d2/2.
have hm:0<Order.min d1 d2 by rewrite lt_min hd1.
have hr:0<r by rewrite divr_gt0.
have hrm:r<Order.min d1 d2 by rewrite ltr_pdivrMr// ltr_pMr// ltr1n.
have hr1:r<d1 by apply:(lt_le_trans hrm);rewrite ge_min lexx.
have hr2:r<d2 by apply:(lt_le_trans hrm);rewrite ge_min lexx orbT.
have hQr:value k (Q r) psi<=g r.
  rewrite -lee_fin;apply:(le_trans _ (hM r hr)).
  apply:(extended_supremum_upper (@CurrentMass.laws R h2 N k U hU (Q r))).
  by exists psi.
have h1:=hD1 r hr hr1;have h3:=hD2 r hr hr2.
move:h1 h3;rewrite !ltr_norml=>/andP[h1 h1'] /andP[h3 h3'].
lra.
Qed.

Variable K:smooth_compact_set hNX U.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).

(** Source for [slice_quotient_mass_bound]: "M(T restricted f^#
    [B(y,rho) ^ Omega]) <= ..." with the bound Lip(f|K)^n ||T||(f^-1
    B(y,rho)) of 4.3.1, p. 436, Federer 4.3.2, p. 438, divided by
    alpha(n) rho^n.  Supporting lemma. *)
Lemma slice_quotient_mass_bound (T:C (k+n)) (hFlat:FlatK (k+n) T)
    (hFin:(M (k+n) T< +oo)%E) (hR:rep (k+n) T) (hT:flat (k+n) T) (y:Y)
    (r:R):
  0<r->(M k (quotient T hT y r)<=((alpha*r^+n)^-1*
    (L^+n*fine (var (k+n) T hR (fT @^-1` ball y r))))%:E)%E.
Proof.
move=>hr.
have hA:0<alpha*r^+n.
  by rewrite mulr_gt0// ?exprn_gt0//;exact:(euclidean_unit_ball_volumeE R n).2.
apply:(extended_supremum_least (@CurrentMass.laws R h2 N k U hU _))=>z.
move=>[psi [hPsi <-]].
rewrite lee_fin map_slice_ball_quotient_value.
apply:(le_trans (ler_norm _)).
rewrite normrM gtr0_norm ?invr_gt0// ler_pM2l ?invr_gt0//.
apply:(le_trans (@map_slice_functional_ball_value_bound R h2 N n k U hU f
  hLocal K L hLeast T hFlat hFin hR hT y r psi)).
have hL0:0<=L^+n:=exprn_ge0 _ (least_metric_lipschitz_bound hLeast).1.
have hv:0<=fine (var (k+n) T hR (fT @^-1` ball y r)).
  apply:fine_ge0;apply:(measure_nonnegative (distribution_representation_measure
    (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N (k+n) U hU T hR)))).
have hnu:=map_slice_unit_test_seminorm K hPsi.
rewrite ler_wpM2r// -[X in _<=X]mulr1 ler_wpM2l//.
Qed.

(** Source for [slice_mass_density_bound]: "M<T,f,y> <= Theta^n(f#
    ||T restricted f^# Omega||, y)" and the finiteness of
    Theta^n(f# ||T||, y) for L^n almost all y (2.9.5), Federer 4.3.2,
    p. 439, in the form: for T in F_(m,K)(U) with M(T) < infinity and
    mu = f# ||T||, for L^n almost all y the slice <T,f,y> exists and
    M<T,f,y> <= Lip(f|K)^n Theta^n(mu,y) < infinity, where
    Theta^n(mu,y) = D(mu,L^n,y) = lim mu B(y,rho)/(alpha(n) rho^n).
    Supporting theorem for 4.3.2 (2) and (3). *)
Theorem slice_mass_density_bound (T:C (k+n)) (hFlat:FlatK (k+n) T)
    (hFin:(M (k+n) T< +oo)%E) (hT:flat (k+n) T):
  exists mu:set YT->\bar R,is_derivation_measure mu /\ mu setT=M (k+n) T /\
    measure_almost_everywhere Leb [set y|exists t:R,0<=t /\
      partial_function_graph (measure_derivate mu Leb Vr) y t%:E /\
      slice_at T hT y (slice T hT y) /\
      (M k (slice T hT y)<=(L^+n*t)%:E)%E] /\
    exists c,is_measure_subset_integral Leb setT
      (measure_derivate mu Leb Vr) c /\ (c<=mu setT)%E.
Proof.
have hR:=@current_finite_mass_representation R h2 N (k+n) U hU _ hFin.
have h0fin:(M (k+n).+1 0< +oo)%E.
  by rewrite (@current_mass_zero R h2 N (k+n).+1 U hU);exact:ltry.
have h0:=@current_finite_mass_representation R h2 N (k+n).+1 U hU _ h0fin.
pose mu:=map_slice_density_measure f hR h0.
have hSuppR:=@flat_current_supported_support R h2 N (k+n) U hU K _ hFlat.
have hMu:=@map_slice_density_measure_derivation R h2 N n k U hU f hLocal K _
  hR _ h0 hSuppR (@current_support_zero_subset R h2 N (k+n).+1 U hU K) hFin
  h0fin.
have hTot:mu setT=M (k+n) T.
  by rewrite /mu map_slice_density_measure_total
    (@current_mass_zero R h2 N (k+n).+1 U hU) adde0.
have hFinMu:(mu setT< +oo)%E by rewrite hTot.
exists mu;split=>//;split=>//;split;last first.
  have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
  have hLm:=derivation_measure_law (derivation_context_measure hCtx).
  have[_ hInt]:=federer_2_9_7 hCtx hMu (measure_measurable_whole hLm).
  exists (measure_continuous_part mu Leb setT);split=>//.
  exact:(measure_continuous_part_le hLm
    (derivation_measure_borel_regular hMu)).
have hAE:=measure_almost_everywhere_and hLeb
  (map_slice_density_radial_limit hMu hFinMu)
  (map_slice_exists_almost hLocal hT).
apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y [[t [ht [hG hLim]]] hS].
exists t;do 3!split=>//.
apply:(@slice_mass_radial_bound (fun r=>quotient T hT y r) (slice T hT y)
  _ _ hS _ (slice_radial_limit_scale (L^+n) hLim)).
move=>r hr;apply:(le_trans (slice_quotient_mass_bound hFlat hFin hR hT y hr)).
have hA:0<alpha*r^+n.
  by rewrite mulr_gt0// ?exprn_gt0//;exact:(euclidean_unit_ball_volumeE R n).2.
have hL0:0<=L^+n:=exprn_ge0 _ (least_metric_lipschitz_bound hLeast).1.
have hv:fine (var (k+n) T hR (fT @^-1` ball y r))<=fine (mu (ball y r)).
  rewrite /mu /map_slice_density_measure.
  rewrite (map_slice_variation_preimage_finite f hR _ hFin).
  rewrite (map_slice_variation_preimage_finite f h0 _ h0fin) -EFinD /=.
  rewrite lerDl;apply:fine_ge0;apply:(measure_nonnegative
    (distribution_representation_measure
    (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N (k+n).+1 U hU 0 h0)))).
rewrite lee_fin mulrCA;apply:ler_wpM2l=>//.
rewrite mulrC;apply:ler_wpM2r=>//.
by rewrite invr_ge0 ltW.
Qed.

(** Source for [slice_mass_upper_integral]: "integral^* |Phi(y)|
    M<T,f,y> dL^n y <= integral |Phi(y)| Theta^n(f# ||T restricted f^#
    Omega||, y) dL^n y <= ... <= [Lip(f|K)]^n ||T|| (|Phi| o f)",
    Federer 4.3.2 (2), pp. 438-439, by 2.9.7, for Phi = 1: the upper
    integral (2.4.2) of M<T,f,y> is at most Lip(f|K)^n M(T).
    Supporting theorem (the case Phi = 1 of the inequality of (2)). *)
Theorem slice_mass_upper_integral (T:C (k+n)) (hFlat:FlatK (k+n) T)
    (hFin:(M (k+n) T< +oo)%E) (hT:flat (k+n) T):
  (measure_subset_upper_integral Leb setT
    (partial_function_total (fun y:YT=>M k (slice T hT y)))<=
  (L^+n)%:E*M (k+n) T)%E.
Proof.
have[mu [hMu [hTot [hAE [c [hInt hc]]]]]]:=
  slice_mass_density_bound hFlat hFin hT.
have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
have hLm:=derivation_measure_law (derivation_context_measure hCtx).
have hm:=derivation_measure_law hMu.
pose D:=measure_derivate mu Leb Vr.
pose Dz:=partial_function_zero_extension (0:extended_real_line R) setT D.
have hUc:c=measure_upper_integral Leb Dz:=measure_upper_integral_unique
  hInt.2.1 (measure_upper_integral_specification Leb Dz).
have hL0:0<=L^+n:=exprn_ge0 _ (least_metric_lipschitz_bound hLeast).1.
have hFinMu:(mu setT< +oo)%E by rewrite hTot.
pose m:=fine (mu setT).
have h0:(0<=mu setT)%E:=measure_nonnegative hm setT.
have hmE:mu setT=m%:E by rewrite /m fineK// ge0_fin_numE.
have hm0:0<=m by rewrite /m fine_ge0.
rewrite -hTot hmE -EFinM.
apply/lee_addgt0Pr=>e he.
pose s:=L^+n+e/(m+1).
have hm1:0<m+1 by rewrite ltr_pwDr.
have hem:0<e/(m+1) by rewrite divr_gt0.
have hs:0<s by rewrite /s ltr_pwDr.
have hScale:=measure_upper_integral_positive_scale hLm Dz hs.
have hLe:measure_almost_everywhere Leb
    (partial_extended_le_locus (partial_function_zero_extension
      (0:extended_real_line R) setT
      (partial_function_total (fun y:YT=>M k (slice T hT y))))
    (partial_extended_function_scale s Dz)).
  apply:(measure_almost_everywhere_mono hLeb _ hAE).
  move=>y [t [ht [hGraph [_ hM]]]].
  exists (M k (slice T hT y)),(s%:E*t%:E)%E.
  split;first by apply/partial_function_zero_extension_on.
  split.
    exists t%:E;split=>//.
    by apply/partial_function_zero_extension_on.
  apply:(le_trans hM);rewrite -EFinM lee_fin.
  by apply:ler_wpM2r=>//;rewrite /s lerDl ltW.
apply:(le_trans (measure_upper_integral_monotone hLm hLe)).
rewrite hScale -hUc.
have hs0:(0<=s%:E)%E by rewrite lee_fin ltW.
apply:(le_trans (lee_wpmul2l hs0 hc)).
rewrite hmE -EFinM -EFinD lee_fin /s mulrDl lerD2l.
rewrite mulrAC ler_pdivrMr// ler_pM2l//.
by rewrite lerDl.
Qed.

End SlicePropertiesMass.
