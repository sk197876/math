(** Federer (1969), 4.3.1, p. 437: existence of the slices <T,f,y>.

    "Choosing S as in the preceding paragraph and taking mu = f#(||T -
    dS|| + ||S||), we also see from 2.9.7 that
      integral Theta^n(mu,y) dL^n y <= mu(R^n) = M(T - dS) + M(S) =
      F_K(T).
    We also choose a countable subset C of D^(m-n)(U) which is F_K dense
    in D^(m-n)(U), see 4.1.2 [here: 2.5.20 and 4.1.29].  Then L^n almost
    all points y have the property that the above limit exists for every
    psi in C, and also Theta^n(mu,y) < infinity; for each such y we apply
    the estimate
      F_K(T restricted f^# [B(y,rho) ^ Omega]/[alpha(n) rho^n]) <=
      Lip(f|K)^n mu B(y,rho)/[alpha(n) rho^n]
    to infer that the limit in question exists for every psi, and that
    F_K <T,f,y> <= Lip(f|K)^n Theta^n(mu,y)."
    Theta^n(mu,y) is the derivate of mu with respect to L^n for the
    centred closed balls (2.9.5); it is also the limit of mu
    B(y,rho)/[alpha(n) rho^n] as rho -> 0+. *)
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
  MeasureUpperIntegralScale MeasureIntegralUniqueness MeasureIntegralBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceDensityRadius.
Variable R:realType.
Variable n:nat.
Local Notation Y:=(R_n R n).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation alpha:=(euclidean_unit_ball_volume R n).
Local Notation ball y r:=(@metric_closed_ball R [the metricType R of YT] y r).
Local Notation Vr:=(@centered_closed_ball_relation R [the metricType R of YT]).

(** Source for [map_slice_density_radial_limit]: "Theta^n(mu,y) <
    infinity" for L^n almost all y, Federer 4.3.1, p. 437, by 2.9.5:
    the derivate D(mu,L^n,y) exists and is finite, and it equals the
    limit of mu B(y,rho)/[alpha(n) rho^n] as rho -> 0+ (2.9.1, 2.9.15).
    Supporting lemma. *)
Lemma map_slice_density_radial_limit (mu:set YT->\bar R):
  is_derivation_measure mu->(mu setT< +oo)%E->
  measure_almost_everywhere Leb [set y:YT|exists t:R,0<=t /\
    partial_function_graph (measure_derivate mu Leb Vr) y t%:E /\
    map_slice_radial_limit (fun r=>fine (mu (ball y r))/(alpha*r^+n)) t].
Proof.
move=>hMu hFin.
have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
have hLebD:=derivation_context_measure hCtx.
have hm:=derivation_measure_law hMu.
have hAlpha:=(euclidean_unit_ball_volumeE R n).2.
apply:(measure_almost_everywhere_mono hLeb _ (federer_2_9_5 hCtx hMu)).
move=>y [q [hq [hq0 hqoo]]].
have hqE:q=(fine q)%:E by rewrite fineK// ge0_fin_numE.
rewrite hqE in hq.
have[hUp hLow]:=centered_finite_derivate_radius_limits hLebD hq.
exists (fine q);split;first by rewrite fine_ge0.
split=>// e he.
have he2:0<e/2 by rewrite divr_gt0// ltr0n.
move:hUp=>/eqP;rewrite eq_le=>/andP[hU1 _].
move:hLow=>/eqP;rewrite eq_le=>/andP[_ hL1].
have[d1 [hd1 hD1]]:=positive_radius_upper_finite_approximation hU1 he2.
have[d2 [hd2 hD2]]:=positive_radius_lower_finite_approximation hL1 he2.
exists (Num.min d1 d2);split;first by rewrite lt_min hd1 hd2.
move=>r hr;rewrite lt_min=>/andP[hr1 hr2].
have hpos:0<alpha*r^+n by rewrite mulr_gt0// exprn_gt0.
have hB:Leb (ball y r)=(alpha*r^+n)%:E:=map_slice_ball_volume y (ltW hr).
have hMB:mu (ball y r)=(fine (mu (ball y r)))%:E.
  rewrite fineK// ge0_fin_numE;last exact:(measure_nonnegative hm).
  exact:(le_lt_trans (@measure_mono R _ mu hm _ setT (@subsetT _ _)) hFin).
have hRatio:(mu (ball y r)/Leb (ball y r)=
    (fine (mu (ball y r))/(alpha*r^+n))%:E)%E.
  by rewrite hB {1}hMB inver gt_eqF//= -EFinM.
have h1:(mu (ball y r)/Leb (ball y r)<=(fine q+e/2)%:E)%E:=
  hD1 r (introT andP (conj hr hr1)).
have h2:((fine q-e/2)%:E<=mu (ball y r)/Leb (ball y r))%E:=
  hD2 r (introT andP (conj hr hr2)).
rewrite hRatio lee_fin in h1;rewrite hRatio lee_fin in h2.
set x:=fine (mu (ball y r))/(alpha*r^+n) in h1 h2 *.
rewrite ltr_distl;apply/andP;split;lra.
Qed.
End MapSliceDensityRadius.

Section MapSliceExistence.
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
Arguments hU : clear implicits.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Variable K:smooth_compact_set hNX U.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation Flat:=(@current_flat_test_seminorm R h2 N k U hU K).
Local Notation spt d T:=(@current_support R h2 N U hU d T).
Local Notation FK d T:=(@current_flat_norm R h2 N d U hU K T).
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

(** Source for [map_slice_exists_at]: "for each such y we apply the
    estimate F_K(T restricted f^# [B(y,rho) ^ Omega]/[alpha(n) rho^n])
    <= Lip(f|K)^n mu B(y,rho)/[alpha(n) rho^n] to infer that the limit
    in question exists for every psi, and that F_K <T,f,y> <= Lip(f|K)^n
    Theta^n(mu,y)", Federer 4.3.1, p. 437; the limit functional is a
    current supported in K by 4.1.12.  Supporting lemma (one point y). *)
Lemma map_slice_exists_at (T:C (k+n)) (hT:flat (k+n) T) (y:Y)
    (Cd:set (DT k)) (dens:R->R) (t:R):
  (forall (psi:DT k) (eps:R),0<eps->exists chi,Cd chi /\ Flat (psi-chi)<eps)->
  0<=t->
  (forall r:R,0<r->forall psi,
    `|value k (quotient T hT y r) psi|<=L^+n*dens r*Flat psi)->
  map_slice_radial_limit dens t->
  (forall chi,Cd chi->exists l,map_slice_radial_limit
    (fun r=>value k (quotient T hT y r) chi) l)->
  exists Z:C k,slice_at T hT y Z /\ spt k Z `<=` smooth_compact_carrier K /\
    (FK k Z<=(L^+n*t)%:E)%E.
Proof.
move=>hCd ht hq hm hC.
have hF0:forall psi:DT k,0<=Flat psi:=
  real_seminorm_nonnegative (@current_flat_test_is_seminorm R h2 N k U hU K).
have hL0:0<=L^+n:=exprn_ge0 _ (least_metric_lipschitz_bound hLeast).1.
have[Lam [hLam hB]]:=@map_slice_limit_extension R (DT k) Flat hF0 Cd hCd
  (fun r=>value k (quotient T hT y r)) dens (L^+n) t hL0 hq hm hC.
have hDual:=@current_flat_dual_upper_from_bound R h2 N k U hU K Lam (L^+n*t)
  (mulr_ge0 hL0 ht) hB.
have[Z [hZ hSupp]]:=@current_finite_flat_supported_current R h2 N k U hU K
  Lam (le_lt_trans hDual (ltry _)).
exists Z;split;[|split]=>//.
- by move=>psi;rewrite hZ;exact:hLam.
- by rewrite /current_flat_norm hZ.
Qed.

(** Source for [federer_4_3_1_slice_existence]: "Choosing S as in the
    preceding paragraph and taking mu = f#(||T - dS|| + ||S||), we also
    see from 2.9.7 that integral Theta^n(mu,y) dL^n y <= mu(R^n) = M(T -
    dS) + M(S) = F_K(T). ... Then L^n almost all points y have the
    property that the above limit exists for every psi in C, and also
    Theta^n(mu,y) < infinity; for each such y ... the limit in question
    exists for every psi, and F_K <T,f,y> <= Lip(f|K)^n Theta^n(mu,y)",
    Federer 4.3.1, p. 437.  Direct formalisation: Theta^n(mu,y) = t is
    both the derivate D(mu,L^n,y) for centred closed balls and the
    limit of mu B(y,rho)/[alpha(n) rho^n]; the integral of the derivate
    is the absolutely continuous part c of mu (2.9.7). *)
Theorem federer_4_3_1_slice_existence (T:C (k+n)) (hFlat:FlatK (k+n) T)
    (hT:flat (k+n) T):
  exists mu:set YT->\bar R,is_derivation_measure mu /\
    mu setT=FK (k+n) T /\ (mu setT< +oo)%E /\
    (exists c,is_measure_subset_integral Leb setT
      (measure_derivate mu Leb Vr) c /\ (c<=mu setT)%E) /\
    measure_almost_everywhere Leb [set y|exists t:R,0<=t /\
      partial_function_graph (measure_derivate mu Leb Vr) y t%:E /\
      map_slice_radial_limit (fun r=>fine (mu (ball y r))/(alpha*r^+n)) t /\
      slice_at T hT y (slice T hT y) /\
      spt k (slice T hT y) `<=` smooth_compact_carrier K /\
      (FK k (slice T hT y)<=(L^+n*t)%:E)%E].
Proof.
have[S [hSF [hMin [hRF [hSfin hRfin]]]]]:=
  @flat_current_attained_flat_filling R h2 N (k+n) U hU K T hFlat.
have hR:=@current_finite_mass_representation R h2 N (k+n) U hU _ hRfin.
have hS:=@current_finite_mass_representation R h2 N (k+n).+1 U hU _ hSfin.
pose mu:=map_slice_density_measure f hR hS.
have hSuppR:=@flat_current_supported_support R h2 N (k+n) U hU K _ hRF.
have hSuppS:=@flat_current_supported_support R h2 N (k+n).+1 U hU K _ hSF.
have hMu:is_derivation_measure mu:=
  @map_slice_density_measure_derivation R h2 N n k U hU f hLocal K _ hR _ hS
    hSuppR hSuppS hRfin hSfin.
have hTot:mu setT=FK (k+n) T.
  by rewrite /mu map_slice_density_measure_total hMin.2.1.
have hFinMu:(mu setT< +oo)%E.
  by rewrite /mu map_slice_density_measure_total lte_add_pinfty.
have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
have hLm:=derivation_measure_law (derivation_context_measure hCtx).
exists mu;split=>//;split=>//;split=>//;split.
  have[_ hInt]:=federer_2_9_7 hCtx hMu (measure_measurable_whole hLm).
  exists (measure_continuous_part mu Leb setT);split=>//.
  exact:(measure_continuous_part_le hLm (derivation_measure_borel_regular hMu)).
have[Cd [hCount hCd]]:=map_slice_test_flat_dense h2 k hU K.
have hAll:measure_almost_everywhere Leb (\bigcap_(chi in Cd) [set y|exists l,
    map_slice_radial_limit (fun r=>value k (quotient T hT y r) chi) l]).
  apply:(measure_almost_everywhere_countable hLeb hCount)=>chi _.
  have[g hg]:=map_slice_top_density_exists (map_slice_image_flat hLocal hT chi).
  apply:(measure_almost_everywhere_mono hLeb _
    (federer_4_3_1_slice_limit_formula hg))=>y hy.
  by exists ((-1)^+(n*k)*pairing (compact_summable_field_value g y)
    (map_slice_volume_form h2 n)).
have hRad:=map_slice_density_radial_limit hMu hFinMu.
have hAlpha:=(euclidean_unit_ball_volumeE R n).2.
apply:(measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hRad hAll)).
move=>y [[t [ht [hGraph hLim]]] hy].
have hq:forall r:R,0<r->forall psi,`|value k (quotient T hT y r) psi|<=
    L^+n*(fine (mu (ball y r))/(alpha*r^+n))*Flat psi.
  move=>r hr psi.
  have hpos:0<alpha*r^+n by rewrite mulr_gt0// exprn_gt0.
  rewrite map_slice_ball_quotient_value normrM gtr0_norm ?invr_gt0//.
  have h:=@map_slice_ball_flat_bound R h2 N n k U hU f hLocal K L hLeast T hT
    S hSF hRF hSfin hRfin hR hS y r psi.
  rewrite -/mu in h.
  have hi:0<=(alpha*r^+n)^-1 by rewrite invr_ge0 ltW.
  have:=ler_wpM2l hi h;lra.
have[Z [hZ [hSupp hFK]]]:=map_slice_exists_at hCd ht hq hLim hy.
exists t;rewrite (map_slice_at_eq hZ).
by do 5!split=>//.
Qed.
(** Source for [federer_4_3_1_slice_flat_upper_integral]: "Next we
    infer that integral^* F_K <T,f,y> dL^n y <= Lip(f|K)^n F_K(T)",
    Federer 4.3.1, p. 437, from F_K <T,f,y> <= Lip(f|K)^n Theta^n(mu,y)
    for L^n almost all y and integral Theta^n(mu,y) dL^n y <= mu(R^n) =
    F_K(T).  Direct formalisation; the upper integral is that of
    2.4.2. *)
Theorem federer_4_3_1_slice_flat_upper_integral (T:C (k+n))
    (hFlat:FlatK (k+n) T) (hT:flat (k+n) T):
  (measure_subset_upper_integral Leb setT
    (partial_function_total (fun y:YT=>FK k (slice T hT y)))<=
  (L^+n)%:E*FK (k+n) T)%E.
Proof.
have[mu [hMu [hTot [hFin [[c [hInt hc]] hAE]]]]]:=
  federer_4_3_1_slice_existence hFlat hT.
have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
have hLm:=derivation_measure_law (derivation_context_measure hCtx).
have hm:=derivation_measure_law hMu.
pose D:=measure_derivate mu Leb Vr.
pose Dz:=partial_function_zero_extension (0:extended_real_line R) setT D.
have hUc:c=measure_upper_integral Leb Dz:=measure_upper_integral_unique
  hInt.2.1 (measure_upper_integral_specification Leb Dz).
have hL0:0<=L^+n:=exprn_ge0 _ (least_metric_lipschitz_bound hLeast).1.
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
pose Fz:=partial_function_zero_extension (0:extended_real_line R) setT
  (partial_function_total (fun y:YT=>FK k (slice T hT y))).
have hLe:measure_almost_everywhere Leb
    (partial_extended_le_locus Fz (partial_extended_function_scale s Dz)).
  apply:(measure_almost_everywhere_mono hLeb _ hAE).
  move=>y [t [ht [hGraph [_ [_ [_ hFK]]]]]].
  exists (FK k (slice T hT y)),(s%:E*t%:E)%E.
  split;first by apply/partial_function_zero_extension_on.
  split.
    exists t%:E;split=>//.
    by apply/partial_function_zero_extension_on.
  apply:(le_trans hFK);rewrite -EFinM lee_fin.
  by apply:ler_wpM2r=>//;rewrite /s lerDl ltW.
apply:(le_trans (measure_upper_integral_monotone hLm hLe)).
rewrite hScale -hUc.
have hs0:(0<=s%:E)%E by rewrite lee_fin ltW.
apply:(le_trans (lee_wpmul2l hs0 hc)).
rewrite hmE -EFinM -EFinD lee_fin /s mulrDl lerD2l.
rewrite mulrAC ler_pdivrMr// ler_pM2l//.
by rewrite lerDl.
Qed.
End MapSliceExistence.
