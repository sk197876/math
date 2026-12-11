(** Federer (1969), 4.3.2 (2), p. 438: restriction of the currents
    T restricted f^# (1_B ^ Omega) to the preimages f^-1 B.

    "in particular T restricted f^# [B(y,rho) ^ Omega] = (T restricted
    f^# Omega) restricted f^-1 B(y,rho)", Federer 4.3.2, p. 438.
    This file proves the identity for every Borel subset B of R^n in
    place of the ball B(y,rho), for T in F_(m,K)(U) representable by
    integration with M(T) < infinity, m = k + n.

    Route.  Federer obtains the display from the first conclusion of
    (2), which "clearly holds in case f and Phi are of class infinity"
    and is extended "by approximation".  The approximation of f does
    not pass to the right side (T restricted f_j^# Omega) restricted
    (Phi o f_j): federer_4_3_1_smooth_limit gives only flat convergence
    of T restricted f_j^# Omega, and restriction by a function is not
    continuous for the flat norm.  Here the display is proved directly:
    by the measure estimate of 4.3.1, p. 436, the variation measures of
    T restricted f^# (1_B ^ Omega) and of T restricted f^# ((1 - 1_B) ^
    Omega) are carried by f^-1 B and by its complement; subadditivity of
    variation measures (4.1.5) and M(R) = 0 => R = 0 then identify the
    first current with the restriction (4.1.7, p. 356) of their sum
    T restricted f^# Omega to f^-1 B. *)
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
  CurrentGlobalComassUP MapSliceCurrentLaws SlicePropertiesIntegral
  MapSliceMeasureBound MapSliceFormLimit CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentMeasurableFinitePartition
  CurrentVariationSubadditive CurrentMassZeroDetection
  CurrentScaledIntegrationRepresentation CurrentRepresentedDensityVariation
  CurrentRepresentableLinear CurrentVariationCongruence MeasureFiniteClosure
  MeasureRestriction MeasureDensityUP MeasureDensity BorelFunctionUP
  BorelFunctionBasic MeasureUpperAlmostEquality BorelCharacteristicBaire
  CurrentMeasurableMultiplierUP OpenCurrentDensityUP
  CurrentMeasurableRestrictionWhole.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_density_null]: the measure with density g
    (Federer 2.4.10, p. 85) vanishes on a set where g vanishes; used
    with g = Lip(f|K)^n ||phi(f(x))|| for the measure estimate of
    4.3.1, p. 436, in 4.3.2, p. 438.  Supporting lemma. *)
Lemma slice_density_null (R:realType) (X:choiceType) (mu:set X->\bar R)
    (hm:is_measure mu) (g:X->R) (A:set X):
  (forall x,0<=g x)->(forall x,A x->g x=0)->
  measure_with_density mu (real_total_integrand g) A=0%E.
Proof.
move=>hPos hZero.
have hpos:=map_slice_real_nonnegative_locus hm hPos.
have hpm:=measure_with_density_is_measure hm hpos.
apply:(eq_trans _ (measure_empty hpm)).
rewrite !(measure_with_density_laws mu (real_total_integrand g)).
rewrite /measure_subset_upper_integral.
apply:(measure_upper_integral_almost_equal hm).
apply:(measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm)).
move=>x _;exists 0%E;split;apply/partial_function_zero_extension_graph.
  case:(pselect (A x))=>hx;[left|right];split=>//.
  by apply/real_total_integrand_graph;rewrite hZero.
by right;split=>//;case.
Qed.

Section SliceCarriedRestriction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N d:nat.
Local Notation X:=(R_n R N).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R N U).
Local Notation C:=(@current_space R h2 N U hU d).
Local Notation rep:=(@is_integration_representable_current R h2 N d U hU).
Local Notation var P hP:=(@NormalisedCurrent.measure R h2 N d U hU P hP).
Local Notation VN:=(@current_vector_mass R h2 N d).
Local Notation hVN:=(@current_vector_mass_real_norm R h2 N d).
Local Notation restrict P hP A hA:=
  (@current_measurable_restriction R h2 N d U hU P hP A hA).

(** Source for [slice_variation_opp]: ||-P|| = ||P||, Federer 4.1.5,
    p. 350, and 4.1.7, p. 358 (the variation measure is determined by
    any representation with unit density); used in 4.3.2, p. 438.
    Supporting lemma. *)
Lemma slice_variation_opp (P:C) (hP:rep P) (hQ:rep ((-1)*:P)):
  var ((-1)*:P) hQ=var P hP.
Proof.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N d U hU P hP).
pose hm:=distribution_representation_measure hBase.
pose hr:=distribution_representation_radon hBase.
pose eta:=@NormalisedCurrent.auxiliary_density R h2 N d U hU P hP.
have hN1:(-1:R)!=0 by rewrite oppr_eq0 oner_eq0.
have hRepN:=@current_nonzero_scaled_integration_representation R h2 N d U hU
  (var P hP) eta P (-1) hN1 hBase.
have hFieldN:@is_locally_integrable_open_current_density R h2 N d U
    (var P hP) (fun x=>(-1)*:eta x).
  exact:conj (distribution_representation_weak_measurable hRepN)
    (distribution_representation_compact_norm hRepN).
have hField:@is_locally_integrable_open_current_density R h2 N d U
    (var P hP) eta.
  exact:conj (distribution_representation_weak_measurable hBase)
    (distribution_representation_compact_norm hBase).
rewrite (current_represented_original_variation hm hr hFieldN hRepN hQ).
apply:(eq_trans _ (esym (current_represented_original_variation hm hr hField
  hBase hP))).
congr (measure_with_density _ (real_total_integrand _));apply:funext=>x/=.
by rewrite (real_seminorm_scale hVN.1) normrN1 mul1r.
Qed.

(** Source for [slice_carried_restriction]: if S = S1 + S2, ||S1|| is
    carried by A and ||S2|| by the complement of A, then S restricted
    A = S1; Federer 4.1.7, p. 356 (restriction), with 4.1.5, p. 349
    (||S1 + S2|| <= ||S1|| + ||S2||).  Supporting lemma for the display
    "T restricted f^# [B(y,rho) ^ Omega] = (T restricted f^# Omega)
    restricted f^-1 B(y,rho)", Federer 4.3.2, p. 438. *)
Lemma slice_carried_restriction (S S1 S2:C) (hS:rep S) (hS1:rep S1)
    (hS2:rep S2) (A:set UT) (hA:measure_measurable (var S hS) A):
  S=S1+S2->var S1 hS1 (~`A)=0%E->var S2 hS2 A=0%E->restrict S hS A hA=S1.
Proof.
move=>hSum hNull1 hNull2.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N d U hU S hS)).
have hAc:=measure_measurable_complement hA.
pose P:=restrict S hS A hA.
pose Q:=restrict S hS (~`A) hAc.
have hP:rep P:=@current_measurable_restriction_representable R h2 N d U hU
  S hS A hA.
have hQ:rep Q:=@current_measurable_restriction_representable R h2 N d U hU
  S hS (~`A) hAc.
have hPQ:S = P + Q.
  pose B:=fun b:bool=>if b then A else ~`A.
  have hB:forall b,measure_measurable (var S hS) (B b) by case.
  have hCover:measure_almost_everywhere (var S hS)
      [set x|exists i,B i x /\ forall j,B j x->j = i].
    apply:(measure_almost_everywhere_mono hm _
      (measure_almost_everywhere_true hm))=>x _.
    case:(pselect (A x))=>hx.
    - by exists true;split=>//;case=>// hc;case:(hc hx).
    - by exists false;split=>//;case=>// hc;case:(hx hc).
  have:=@current_measurable_finite_partition R h2 N d U hU S hS bool B hB
    hCover.
  rewrite big_bool.
  rewrite (@current_measurable_restriction_set_congruence R h2 N d U hU S hS
    (B true) A (hB true) hA erefl).
  by rewrite (@current_measurable_restriction_set_congruence R h2 N d U hU S
    hS (B false) (~`A) (hB false) hAc erefl).
have hN1:rep ((-1)*:S1).
  have:=represented_current_linear (-1) hS1
    (@represented_current_zero R h2 N d U hU).
  by rewrite addr0.
have hNQ:rep ((-1)*:Q).
  have:=represented_current_linear (-1) hQ
    (@represented_current_zero R h2 N d U hU).
  by rewrite addr0.
pose D:=(-1)*:S1+P.
have hD:rep D:=represented_current_linear (-1) hS1 hP.
have hD2:rep ((-1)*:Q+S2):=represented_current_linear (-1) hQ hS2.
have hDD2:D=(-1)*:Q+S2.
  rewrite /D !scaleN1r.
  have->:P = S1 + S2 - Q by rewrite -hSum hPQ addrK.
  by rewrite addrA addKr addrC.
have hmD:=distribution_representation_measure
  (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N d U hU D hD)).
have hRestrict B hB0 hR0:var (restrict S hS B hB0) hR0=
    measure_restrict (var S hS) B.
  exact:(@current_measurable_restriction_variation R h2 N d U hU S hS B hB0
    hR0).
have hOut:var D hD (~`A)=0%E.
  apply:le_anti;rewrite (measure_nonnegative hmD) andbT.
  apply:(le_trans (current_variation_subadditive hN1 hP hD (~`A))).
  rewrite (@slice_variation_opp S1 hS1 hN1) hNull1 add0e /P hRestrict.
  by rewrite /measure_restrict setICr (measure_empty hm).
have hIn:var D hD A=0%E.
  apply:le_anti;rewrite (measure_nonnegative hmD) andbT.
  rewrite (current_variation_current_congruence hD hD2 hDD2).
  apply:(le_trans (current_variation_subadditive hNQ hS2 hD2 A)).
  rewrite (@slice_variation_opp Q hQ hNQ) hNull2 adde0 /Q hRestrict.
  by rewrite /measure_restrict setICl (measure_empty hm).
have hMass:@CurrentMass.value R h2 N d U hU D=0%E.
  rewrite (current_represented_mass_total hD).
  apply:le_anti;rewrite (measure_nonnegative hmD) andbT.
  have hCov:setT `<=` A `|` ~`A.
    by move=>x _;case:(pselect (A x))=>hx;[left|right].
  apply:(le_trans (measure_binary_cover hmD hCov)).
  by rewrite hIn hOut adde0.
have hD0:=@current_mass_zero_implies_zero R h2 N d U hU D hMass.
apply/eqP;rewrite -subr_eq0 addrC -scaleN1r;apply/eqP;exact:hD0.
Qed.

End SliceCarriedRestriction.

Section SliceIndicatorRestriction.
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
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation Omega:=(map_slice_volume_form h2 n).
Local Notation PhiOmega Phi:=(slice_scalar_volume_form h2 Phi).

(** Source for [slice_indicator]: the characteristic function of a
    subset B of R^n (Federer 2.2.14, p. 70), written B in "T restricted
    f^# [B(y,rho) ^ Omega]", Federer 4.3.2, p. 438.  Definition. *)
Definition slice_indicator (B:set Y) (y:Y):R:=if pselect (B y) then 1 else 0.

(** Source for [slice_indicator_bounded_baire]: the characteristic
    function of a Borel set is a bounded real valued Baire function,
    Federer 2.2.15, p. 70, as required in 4.3.2, p. 438.  Supporting
    lemma. *)
Lemma slice_indicator_bounded_baire (B:set YT):
  borel_set B->is_slice_bounded_baire_function (slice_indicator B).
Proof.
move=>hB;split.
  apply:(borel_characteristic_baire hB);split=>y hy;rewrite /slice_indicator.
  - by case:(pselect (B y))=>// hc;case:(hc hy).
  - by case:(pselect (B y))=>// hc;case:(hy hc).
exists 1;split;first exact:ler01.
by move=>y;rewrite /slice_indicator;case:(pselect (B y))=>hb /=;
  rewrite ?normr1 ?normr0 ?ler01.
Qed.

(** Source for [slice_volume_field_baire]: the constant form Omega =
    DY_1 ^ ... ^ DY_n of 4.3.1, p. 437, is a bounded Baire form, so
    that T restricted f^# Omega is defined (4.3.1, p. 435), as used in
    4.3.2 (2), p. 438.  Supporting lemma. *)
Lemma slice_volume_field_baire:
  is_map_slice_bounded_baire_form h2 (fun _:Y=>Omega).
Proof.
have hOne:is_slice_bounded_baire_function (fun _:Y=>1:R).
  split;first by apply:continuous_baire_function;exact:cst_continuous.
  by exists 1;split=>[|y];rewrite ?normr1 ?ler01.
have:=slice_scalar_volume_form_baire h2 hOne.
have->:PhiOmega (fun _:Y=>1:R)=fun _:Y=>Omega.
  by apply:funext=>y;rewrite /slice_scalar_volume_form scale1r.
done.
Qed.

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
Local Notation fT:=(fun x:UT=>(f (set_val x):YT)).

(** Source for [slice_preimage_measurable]: f^-1 B is ||P|| measurable
    for every Borel set B of R^n, because f is continuous and ||P|| is
    a Radon measure (Federer 2.2.14, p. 70, 2.2.5, p. 61, and 4.1.7,
    p. 358); used for f^-1 B(y,rho) in 4.3.2, p. 438.  Supporting
    lemma. *)
Lemma slice_preimage_measurable d (P:C d) (hP:rep d P) (B:set YT):
  borel_set B->measure_measurable (var d P hP) (fT @^-1` B).
Proof.
move=>hB.
pose hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N d U hU P hP).
pose hm:=distribution_representation_measure hBase.
pose hr:=distribution_representation_radon hBase.
apply:(@borel_regular_borel_measurable R UT _ hm (radon_borel_regular hm hr)).
apply:(borel_function_preimage _ hB).
apply:continuous_borel_function.
exact:(map_slice_domain_map_continuous hU hLocal).
Qed.

Variable K:smooth_compact_set hNX U.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).

(** Source for [slice_volume_contraction_representable]: if M(T) <
    infinity, then T restricted f^# Omega is representable by
    integration, Federer 4.3.1, p. 436 (measure estimate), as presumed
    in 4.3.2 (2), p. 438.  Supporting lemma. *)
Lemma slice_volume_contraction_representable (T:C (k+n)) (hR:rep (k+n) T)
    (hFlat:FlatK (k+n) T) (hFin:(M (k+n) T< +oo)%E) (hT:flat (k+n) T):
  rep k (contraction T hT (fun _:Y=>Omega)).
Proof.
rewrite (Prop_irrelevance hT (ex_intro _ K hFlat)).
exact:(federer_4_3_1_measure_estimate hLocal hR hFlat hFin hLeast
  slice_volume_field_baire).1.
Qed.

(** Source for [slice_indicator_restriction]: "in particular
    T restricted f^# [B(y,rho) ^ Omega] = (T restricted f^# Omega)
    restricted f^-1 B(y,rho)", Federer 4.3.2 (2), p. 438, for M(T) <
    infinity.  Direct formalisation for every Borel set B of R^n in
    place of the closed ball B(y,rho) (B ^ Omega is 1_B Omega); the
    restriction is the measurable restriction of 4.1.7, p. 356, and the
    representability of T restricted f^# Omega and the measurability of
    f^-1 B are arbitrary hypotheses (supplied by
    slice_volume_contraction_representable and
    slice_preimage_measurable).  Proof: measure estimate of 4.3.1 and
    slice_carried_restriction (see the header). *)
Theorem slice_indicator_restriction (T:C (k+n)) (hR:rep (k+n) T)
    (hFlat:FlatK (k+n) T) (hFin:(M (k+n) T< +oo)%E) (hT:flat (k+n) T)
    (B:set YT) (hS:rep k (contraction T hT (fun _:Y=>Omega)))
    (hA:measure_measurable (var k _ hS) (fT @^-1` B)):
  borel_set B->
  contraction T hT (PhiOmega (slice_indicator B))=
    @current_measurable_restriction R h2 N k U hU _ hS (fT @^-1` B) hA.
Proof.
move=>hB;move:hS hA.
rewrite (Prop_irrelevance hT (ex_intro _ K hFlat))=>hS hA.
pose hTF:flat (k+n) T:=ex_intro _ K hFlat.
have hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N (k+n) U hU T hR).
have hm:=distribution_representation_measure hBase.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
have hOm:=slice_volume_field_baire.
have hPhi1:=slice_scalar_volume_form_baire h2
  (slice_indicator_bounded_baire hB).
pose phi2:=fun y=>Omega-PhiOmega (slice_indicator B) y.
have hPhi2:is_map_slice_bounded_baire_form h2 phi2.
  exact:(map_slice_bounded_baire_difference hOm hPhi1).
have[hS1 hEst1]:=federer_4_3_1_measure_estimate hLocal hR hFlat hFin hLeast
  hPhi1.
have[hS2 hEst2]:=federer_4_3_1_measure_estimate hLocal hR hFlat hFin hLeast
  hPhi2.
have hSum:contraction T hTF (fun _:Y=>Omega)=
    contraction T hTF (PhiOmega (slice_indicator B))+contraction T hTF phi2.
  rewrite /phi2 -(map_slice_form_contraction_difference hLocal hTF hOm hPhi1).
  by rewrite addrC subrK.
have hGe (x:UT):0<=L^+n*AN (PhiOmega (slice_indicator B) (f (set_val x))).
  apply:mulr_ge0;first exact:exprn_ge0 hL0.
  exact:(real_seminorm_nonnegative hAN.1 _).
have hGe2 (x:UT):0<=L^+n*AN (phi2 (f (set_val x))).
  apply:mulr_ge0;first exact:exprn_ge0 hL0.
  exact:(real_seminorm_nonnegative hAN.1 _).
apply:esym;apply:(@slice_carried_restriction R h2 N k U hU _ _ _ hS hS1 hS2 _
  hA hSum).
  apply:le_anti;rewrite (measure_nonnegative
    (distribution_representation_measure
    (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N k U hU _ hS1)))) andbT.
  apply:(le_trans (hEst1 hS1 _)).
  rewrite (slice_density_null hm hGe)// =>x hx.
  rewrite /slice_scalar_volume_form /slice_indicator.
  case:(pselect (B (f (set_val x))))=>hb /=;first by case:(hx hb).
  by rewrite (real_seminorm_scale hAN.1) normr0 mul0r mulr0.
apply:le_anti;rewrite (measure_nonnegative (distribution_representation_measure
  (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N k U hU _ hS2)))) andbT.
apply:(le_trans (hEst2 hS2 _)).
rewrite (slice_density_null hm hGe2)// =>x hx.
rewrite /phi2 /slice_scalar_volume_form /slice_indicator.
case:(pselect (B (f (set_val x))))=>hb /=;last by case:(hb hx).
rewrite scale1r subrr -(scale0r Omega) (real_seminorm_scale hAN.1).
by rewrite normr0 mul0r mulr0.
Qed.

End SliceIndicatorRestriction.
