(** Federer (1969), 4.3.2 (2), p. 438: the first conclusion of (2).

    "If M(T) < infinity, then T restricted f^# (Phi ^ Omega) =
    (T restricted f^# Omega) restricted (Phi o f)", for every bounded
    real valued Baire function Phi on R^n.  The right side is the
    restriction of the representable current T restricted f^# Omega by
    the bounded function Phi o f (4.1.7, pp. 355-356): its value on
    psi is the integral of Phi(f(x)) <eta(x), psi(x)> with respect to
    ||T restricted f^# Omega||, where eta is the unit density.

    Route (divergence).  Federer: "The first conclusion of (2) clearly
    holds in case f and Phi are of class infinity; assuming M(T) <
    infinity we readily extend it to general f and Phi by
    approximation."  Here the case of characteristic functions of Borel
    sets is SlicePropertiesRestriction.v (see its header for the gap in
    the approximation of f).  Both sides are linear in Phi, by (1) and
    by the integral formula; a bounded Baire Phi is the uniform limit of
    Borel step functions Phi_m (a greedy dyadic construction), and the
    errors are controlled by the measure estimate of 4.3.1, p. 436, and
    by the integral bound |Phi - Phi_m| <= 2 b / (m + 1). *)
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
  CurrentMeasurableMultiplierUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_baire_precomposition]: a Baire function composed
    with a continuous map is a Baire function, Federer 2.2.15, p. 70
    (the smallest class containing the continuous functions and closed
    under pointwise limits); used for Phi o f in 4.3.2, p. 438.
    Supporting lemma. *)
Lemma slice_baire_precomposition (R:realType) (X Z:topologicalType)
    (W:metricType R) (g:X->Z) (Phi:Z->W):
  continuous g->is_baire_function Phi->is_baire_function (Phi \o g).
Proof.
move=>hg hPhi.
pose G:=[set F:Z->W|is_baire_function (F \o g)].
have hG:is_baire_class G.
  move=>F H hF hLim.
  apply:(baire_function_pointwise_limit (f:=fun j=>F j \o g));first exact:hF.
  by move=>x;exact:(hLim (g x)).
have hC:forall F:Z->W,continuous F->G F.
  move=>F hF;apply:continuous_baire_function=>x.
  by apply:continuous_comp;[exact:hg|exact:hF].
have hLeast:=baire_family_least (baire_functions_specification Z W) hG hC.
exact:(hLeast Phi hPhi).
Qed.

(** Source for [slice_integral_uniform_bound]: |integral F| <= s
    integral G whenever |F| <= s G, Federer 2.4.6-2.4.9 (monotonicity of
    the integral); used for |Phi - Phi_m| in 4.3.2, p. 438.
    Supporting lemma. *)
Lemma slice_integral_uniform_bound (R:realType) (X:choiceType)
    (mu:set X->\bar R) (hm:is_measure mu) (F G:X->R) (a b s:R):
  is_measure_integral mu (real_total_integrand F) a%:E->
  is_measure_integral mu (real_total_integrand G) b%:E->
  (forall x,`|F x|<=s*G x)->`|a|<=s*b.
Proof.
move=>hF hG hB.
have hsG:=real_total_integral_scale hm s hG.
have hLe (P:X->R) c:is_measure_integral mu (real_total_integrand P) c%:E->
    (forall x,P x<=s*G x)->c<=s*b.
  move=>hP hPB;rewrite -lee_fin;apply:(measure_integral_monotone hm hP hsG).
  apply:(measure_almost_everywhere_mono hm _
    (measure_almost_everywhere_true hm))=>x _.
  exists (P x)%:E,(s*G x)%:E;split;first by apply/real_total_integrand_graph.
  split;first by apply/real_total_integrand_graph.
  by rewrite lee_fin.
rewrite ler_norml;apply/andP;split;last first.
  by apply:(hLe F a hF)=>x;have:=hB x;rewrite ler_norml=>/andP[_ ->].
have:=hLe (fun x=>-1*F x) (-1*a) (real_total_integral_scale hm (-1) hF).
have hN x:-1*F x<=s*G x.
  by have:=hB x;rewrite ler_norml mulN1r lerNl=>/andP[-> _].
by move=>/(_ hN);rewrite mulN1r lerNl=>->.
Qed.

(** Source for [slice_real_null]: a real x with |x| (m + 1) <= b for
    every m is 0 (Archimedean property); used for the limit in Federer
    4.3.2, p. 438.  Supporting lemma. *)
Lemma slice_real_null (R:realType) (x b:R):
  0<=b->(forall m:nat,`|x|*(m.+1)%:R<=b)->x=0.
Proof.
move=>hb hx.
have hb1:0<b+1 by lra.
have h:=@slice_null_from_bounds R (`|x|/(b+1))%:E 1 ltr01.
have:(`|x|/(b+1))%:E=0%E.
  apply:h;first by rewrite lee_fin divr_ge0 ?normr_ge0 ?ltW.
  move=>j;rewrite mul1e lee_fin ler_pdivrMr// mulrC.
  rewrite ler_pdivlMr ?ltr0Sn//;have:=hx j;lra.
move=>h0;have:`|x|/(b+1)=0 by apply:EFin_inj.
move/eqP;rewrite mulf_eq0 invr_eq0 normr_eq0=>/orP[/eqP//|/eqP h1].
by move:hb1;rewrite h1 ltxx.
Qed.

Section SliceGreedy.
Variable R:realType.
Variable Z:Type.
Variable Psi:Z->R.
Variable c:R.

(** Source for [slice_greedy_scale]: the step c / 2^m of the dyadic
    approximation of a bounded Borel function by Borel step functions,
    Federer 2.3.3, p. 72, used in 4.3.2, p. 438.  Definition. *)
Fixpoint slice_greedy_scale (m:nat):R:=
  if m is j.+1 then slice_greedy_scale j/2 else c.

(** Source for [slice_greedy]: the greedy dyadic step functions
    G_(m+1) = G_m + c 2^-(m+1) 1_{c 2^-(m+1) <= Psi - G_m}, which
    approximate Psi uniformly from below (Federer 2.3.3, p. 72); used
    for the approximation of Phi in 4.3.2, p. 438.  Definition. *)
Fixpoint slice_greedy (m:nat):Z->R:=
  if m is j.+1 then
    fun z=>slice_greedy j z+slice_greedy_scale j.+1*
      (if pselect (slice_greedy_scale j.+1<=Psi z-slice_greedy j z) then 1
       else 0)
  else fun=>0.

(** Source for [slice_greedy_error]: 0 <= Psi - G_m <= c 2^-m when
    0 <= Psi <= c, Federer 2.3.3, p. 72, as used in 4.3.2, p. 438.
    Supporting lemma. *)
Lemma slice_greedy_error m z:0<=Psi z<=c->
  0<=Psi z-slice_greedy m z<=slice_greedy_scale m.
Proof.
move=>/andP[hz0 hz1];elim:m=>[|m /andP[ih0 ih1]] /=.
  by rewrite subr0 hz0 hz1.
case:(pselect _)=>h /=;apply/andP;split.
- rewrite mulr1;lra.
- rewrite mulr1;lra.
- rewrite mulr0;lra.
- have h':Psi z-slice_greedy m z<slice_greedy_scale m/2.
    by rewrite ltNge;apply/negP.
  rewrite mulr0;lra.
Qed.

(** Source for [slice_greedy_scale_bound]: c 2^-m (m + 1) <= c, so the
    steps tend to 0, Federer 2.3.3, p. 72, as used in 4.3.2, p. 438.
    Supporting lemma. *)
Lemma slice_greedy_scale_bound m:0<=c->
  0<=slice_greedy_scale m /\ slice_greedy_scale m*(m.+1)%:R<=c.
Proof.
move=>hc;elim:m=>[|m [ih0 ih1]];first by rewrite /= mulr1.
have->:slice_greedy_scale m.+1=slice_greedy_scale m/2 by [].
have hm:1<=(m.+1)%:R:>R by rewrite ler1n.
have ht0:0<=slice_greedy_scale m/2 by apply:divr_ge0=>//;exact:ler0n.
split=>//;apply:(le_trans _ ih1).
rewrite -natr1 mulrDr mulr1.
have->:slice_greedy_scale m*(m.+1)%:R=
    slice_greedy_scale m/2*(m.+1)%:R+slice_greedy_scale m/2*(m.+1)%:R.
  rewrite -mulrDl -mulr2n -(mulr_natr (slice_greedy_scale m/2) 2).
  by rewrite divfK ?pnatr_eq0.
by rewrite addrC lerD2l;exact:ler_peMr.
Qed.

End SliceGreedy.

Section SliceRestrictionFunction.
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
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation bb Phi:=(is_slice_bounded_baire_function Phi).

(** Source for [slice_bounded_baire_linear]: c Phi1 + Phi2 is a bounded
    real valued Baire function with Phi1 and Phi2, Federer 2.2.15,
    pp. 70-71, as used for Phi in 4.3.2, p. 438.  Supporting lemma. *)
Lemma slice_bounded_baire_linear (c:R) (Phi1 Phi2:Y->R):
  bb Phi1->bb Phi2->bb (fun y=>c*Phi1 y+Phi2 y).
Proof.
move=>[h1 [b1 [hb1 hB1]]] [h2' [b2 [hb2 hB2]]];split.
  exact:(baire_real_add (baire_real_scale c h1) h2').
exists (`|c|*b1+b2);split;first by rewrite addr_ge0 ?mulr_ge0.
move=>y;apply:(le_trans (ler_normD _ _)).
by rewrite normrM lerD// ler_wpM2l.
Qed.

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
Local Notation contraction T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi).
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
Local Notation CP Phi:=(contraction T hT (PhiOmega Phi)).
Variable hS:rep k S.
Local Notation mu:=(var k S hS).
Local Notation eta:=(@NormalisedCurrent.auxiliary_density R h2 N k U hU S hS).
Local Notation test psi x:=(@current_test_value R h2 N U hU k psi x).
Local Notation pair psi x:=(pairing (eta x) (test psi (set_val x))).
Local Notation law Phi P:=(@is_current_measurable_multiplier R h2 N k k U hU
  R^o (fun z (a:R^o)=>a*:z) S hS (fun x:UT=>(Phi (f (set_val x)):R^o)) P).
Local Notation ev psi:=(@current_point_evaluation R h2 N k U hU psi).

(** Source for [slice_law_scalar]: the restriction (T restricted f^#
    Omega) restricted (Phi o f) of 4.1.7, pp. 355-356, acts by psi |->
    integral Phi(f(x)) <eta(x), psi(x)> d||T restricted f^# Omega|| x,
    Federer 4.3.2 (2), p. 438.  Supporting lemma. *)
Lemma slice_law_scalar (Phi:Y->R) (P:C k):
  law Phi P<->forall psi:DT k,is_measure_integral mu
    (real_total_integrand (fun x=>Phi (f (set_val x))*pair psi x))
    (value k P psi)%:E.
Proof.
have hE psi:(fun x:UT=>pairing ((Phi (f (set_val x)):R^o)*:eta x)
    (test psi (set_val x)))=(fun x=>Phi (f (set_val x))*pair psi x).
  by apply:funext=>x;rewrite /pairing linearZ.
split=>h psi;have hp:=h psi;[rewrite -hE|rewrite -hE in hp];exact:hp.
Qed.

(** Source for [slice_contraction_linear]: T restricted f^# ((c Phi1 +
    Phi2) ^ Omega) = c (T restricted f^# (Phi1 ^ Omega)) + T restricted
    f^# (Phi2 ^ Omega), from 4.3.2 (1), p. 438, and the linearity of
    the integral (2.4.4).  Supporting lemma. *)
Lemma slice_contraction_linear (c:R) (Phi1 Phi2:Y->R):
  bb Phi1->bb Phi2->
  CP (fun y=>c*Phi1 y+Phi2 y)=c*:CP Phi1+CP Phi2.
Proof.
move=>h1 h2'.
have h3:=slice_bounded_baire_linear c h1 h2'.
apply:current_values_extensional=>psi.
have i1:=federer_4_3_2_1 hLocal hT psi h1.
have i2:=federer_4_3_2_1 hLocal hT psi h2'.
have i3:=federer_4_3_2_1 hLocal hT psi h3.
have i4:=real_total_integral_add hLeb (real_total_integral_scale hLeb c i1) i2.
have->:value k (c*:CP Phi1+CP Phi2) psi=
    c*value k (CP Phi1) psi+value k (CP Phi2) psi.
  exact:(linearP (ev psi) c (CP Phi1) (CP Phi2)).
have i5:is_measure_integral Leb (real_total_integrand
    (fun y=>(c*Phi1 y+Phi2 y)*value k (slice T hT y) psi))
    (c*value k (CP Phi1) psi+value k (CP Phi2) psi)%:E.
  have->:(fun y=>(c*Phi1 y+Phi2 y)*value k (slice T hT y) psi)=
      (fun y=>c*(Phi1 y*value k (slice T hT y) psi)+
        Phi2 y*value k (slice T hT y) psi).
    by apply:funext=>y;rewrite mulrDl mulrA.
  exact:i4.
exact:(EFin_inj (measure_integral_unique i3 i5)).
Qed.

(** Source for [slice_law_linear]: the identity T restricted f^# (Phi
    ^ Omega) = (T restricted f^# Omega) restricted (Phi o f) is linear
    in Phi, Federer 4.3.2 (2), p. 438, with 2.4.4.  Supporting lemma. *)
Lemma slice_law_linear (c:R) (Phi1 Phi2:Y->R):
  bb Phi1->bb Phi2->law Phi1 (CP Phi1)->law Phi2 (CP Phi2)->
  law (fun y=>c*Phi1 y+Phi2 y) (CP (fun y=>c*Phi1 y+Phi2 y)).
Proof.
move=>h1 h2' /slice_law_scalar l1 /slice_law_scalar l2.
have hm:=distribution_representation_measure
  (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N k U hU S hS)).
apply/(slice_law_scalar (fun y=>c*Phi1 y+Phi2 y))=>psi.
rewrite (slice_contraction_linear c h1 h2').
have->:value k (c*:CP Phi1+CP Phi2) psi=
    c*value k (CP Phi1) psi+value k (CP Phi2) psi.
  exact:(linearP (ev psi) c (CP Phi1) (CP Phi2)).
have i4:=real_total_integral_add hm (real_total_integral_scale hm c (l1 psi))
  (l2 psi).
suff i5:is_measure_integral mu (real_total_integrand
    (fun x=>(c*Phi1 (f (set_val x))+Phi2 (f (set_val x)))*pair psi x))
    (c*value k (CP Phi1) psi+value k (CP Phi2) psi)%:E by exact:i5.
have->:(fun x=>(c*Phi1 (f (set_val x))+Phi2 (f (set_val x)))*pair psi x)=
    (fun x=>c*(Phi1 (f (set_val x))*pair psi x)+
      Phi2 (f (set_val x))*pair psi x).
  by apply:funext=>x;rewrite mulrDl mulrA.
exact:i4.
Qed.

(** Source for [slice_law_indicator]: "T restricted f^# [B ^ Omega] =
    (T restricted f^# Omega) restricted f^-1 B", Federer 4.3.2, p. 438,
    in the form of the restriction by 1_B o f (4.1.7, p. 356), for
    every Borel set B.  Supporting lemma. *)
Lemma slice_law_indicator (B:set YT):
  borel_set B->law (slice_indicator B) (CP (slice_indicator B)).
Proof.
move=>hB.
have hA:=slice_preimage_measurable hLocal hS hB.
rewrite (slice_indicator_restriction hLeast hR hFlat hFin hA hB).
apply/slice_law_scalar=>psi.
have hs:is_characteristic_function (fT @^-1` B)
    (fun x:UT=>slice_indicator B (f (set_val x))).
  split=>x hx;rewrite /slice_indicator.
  - by case:(pselect (B (f (set_val x))))=>// hc;case:(hc hx).
  - by case:(pselect (B (f (set_val x))))=>// hc;case:(hx hc).
have h1:=@current_measurable_restriction_action R h2 N k U hU _ hS _ hA psi.
exact:((@real_subset_characteristic_integral R UT _ _ _ _ _ hs).1 h1).
Qed.

(** Source for [slice_law_greedy]: the identity holds for the dyadic
    step functions -b + G_m approximating Phi + b (slice_greedy),
    Federer 4.3.2 (2), p. 438, from slice_law_indicator and
    slice_law_linear.  Supporting lemma. *)
Lemma slice_law_greedy (Phi:Y->R) (b:R) m:
  bb Phi->(forall y,`|Phi y|<=b)->
  bb (fun y=>-b*1+slice_greedy (fun y=>Phi y+b) (b+b) m y) /\
  law (fun y=>-b*1+slice_greedy (fun y=>Phi y+b) (b+b) m y)
    (CP (fun y=>-b*1+slice_greedy (fun y=>Phi y+b) (b+b) m y)).
Proof.
move=>hPhi hB.
have hb:0<=b by apply:(le_trans _ (hB 0));exact:normr_ge0.
pose G:=slice_greedy (fun y=>Phi y+b) (b+b).
have hOne:bb (fun _:Y=>1:R).
  split;first exact:baire_real_constant.
  by exists 1;split=>[|y];rewrite ?normr1 ?ler01.
have hOneLaw:law (fun _:Y=>1:R) (CP (fun _:Y=>1:R)).
  have hOneE:slice_indicator (@setT YT)=(fun _:Y=>1:R).
    apply:funext=>y;rewrite /slice_indicator.
    by case:pselect=>// hn;exfalso;exact:hn I.
  have h0:=slice_law_indicator (open_borel_set (@openT YT)).
  by rewrite hOneE in h0.
suff[hG hL]:bb (G m) /\ law (G m) (CP (G m)).
  split;first exact:(slice_bounded_baire_linear (-b) hOne hG).
  exact:(slice_law_linear (-b) hOne hG hOneLaw hL).
elim:m=>[|m [ihB ihL]].
  have->:G 0=fun y=>-1*1+1 by apply:funext=>y;rewrite mulN1r addNr.
  split;first exact:(slice_bounded_baire_linear (-1) hOne hOne).
  exact:(slice_law_linear (-1) hOne hOne hOneLaw hOneLaw).
pose d:=slice_greedy_scale (b+b) m.+1.
pose D:=[set y:YT|d<=Phi y+b-G m y].
have hDB:borel_set D.
  have hF:is_baire_function (fun y:YT=>(Phi y+b-G m y:real_line_metric R)).
    have->:(fun y:YT=>(Phi y+b-G m y:real_line_metric R))=
        (fun y=>(Phi y+b)+(-1)*G m y).
      by apply:funext=>y;rewrite mulN1r.
    exact:(baire_real_add (baire_real_add hPhi.1 (baire_real_constant YT b))
      (baire_real_scale (-1) ihB.1)).
  have->:D=(fun y:YT=>(Phi y+b-G m y:real_line_metric R)) @^-1`
      [set t|d<=t] by [].
  exact:(borel_function_preimage (baire_function_borel hF)
    (@closed_borel_set (real_line_metric R) _ (@closed_ge R d))).
have hDb:=slice_indicator_bounded_baire hDB.
have->:G m.+1=fun y=>d*slice_indicator D y+G m y.
  by apply:funext=>y;rewrite /G /= addrC.
split;first exact:(slice_bounded_baire_linear d hDb ihB).
exact:(slice_law_linear d hDb ihB (slice_law_indicator hDB) ihL).
Qed.

(** Source for [federer_4_3_2_2_restriction]: "T restricted f^# (Phi
    ^ Omega) = (T restricted f^# Omega) restricted (Phi o f)", Federer
    4.3.2 (2), p. 438, first relation, for every bounded Baire function
    Phi on R^n; the right side is the restriction of 4.1.7, pp. 355-356,
    by the bounded Baire field Phi o f, as a measurable multiplier. *)
Theorem federer_4_3_2_2_restriction (Phi:Y->R):
  bb Phi->law Phi (CP Phi).
Proof.
move=>hPhi.
have hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N k U hU S hS).
have hm:=distribution_representation_measure hBase.
have hr:=distribution_representation_radon hBase.
have[b [hb hB]]:=hPhi.2.
have hbb:0<=b+b by lra.
have hField:is_locally_summable_current_field (@scalar_absolute_value_norm R)
    mu (fun x:UT=>(Phi (f (set_val x)):R^o)).
  apply:(bounded_baire_field_locally_summable hm hr _ hb)=>[|x];last first.
    exact:hB.
  exact:(baire_continuous_postcomposition
    (@real_scalar_norm_identity_continuous R) (slice_baire_precomposition
    (map_slice_domain_map_continuous hU hLocal) hPhi.1)).
pose Mult:=@CurrentMeasurableMultiplier.value R h2 N k k U hU R^o _ _
  (@scalar_norm_separable R) _
  (@current_density_scalar_multiplication_bounded R h2 N k) S hS _ hField.
have hMult:law Phi Mult:=(@CurrentMeasurableMultiplier.laws R h2 N k k U hU
  R^o _ _ (@scalar_norm_separable R) _
  (@current_density_scalar_multiplication_bounded R h2 N k) S hS _
  hField).1.
apply/(@slice_law_scalar Phi (CP Phi))=>psi.
have hMp:=(@slice_law_scalar Phi Mult).1 hMult psi.
suff->:value k (CP Phi) psi=value k Mult psi by exact:hMp.
have hOneE:slice_indicator (@setT YT)=(fun _:Y=>1:R).
  apply:funext=>y;rewrite /slice_indicator.
  by case:pselect=>// hn;exfalso;exact:hn I.
have hOne:=slice_law_indicator (open_borel_set (@openT YT)).
rewrite hOneE in hOne.
have hI1:=(@slice_law_scalar (fun _:Y=>1:R) _).1 hOne psi.
have[A0 hA0]:summable_real_functions mu (fun x=>`|1*pair psi x|).
  apply:(summable_real_absolute hm).
  by exists (value k (CP (fun _:Y=>1:R)) psi).
have[massT [_ hMass]]:=current_finite_mass_value hFin.
have hC (D:Y->R) (B:R):(forall y,`|D y|<=B)->forall y,AN (PhiOmega D y)<=B.
  move=>hDB y;rewrite /slice_scalar_volume_form (real_seminorm_scale hAN.1).
  apply:(le_trans _ (hDB y)).
  exact:(ler_piMr (normr_ge0 _) (map_slice_volume_form_comass h2 n)).
have hBd0 (D:Y->R) (B:R) (hD:bb D) (hDB:forall y,`|D y|<=B):=
  @map_slice_functional_mass_value_bound R h2 N n k U hU f hLocal K L hLeast
  T hFlat massT hMass hT (PhiOmega D) B psi
  (slice_scalar_volume_form_baire h2 hD) (hC D B hDB).
have[C1 hBd]:exists C1:R,forall (D:Y->R) (B:R),bb D->
    (forall y,`|D y|<=B)->`|value k (CP D) psi|<=B*C1.
  eexists=>D B hD hDB.
  rewrite (@map_slice_form_contraction_value R h2 N n k U hU f hLocal T hT
    _ (slice_scalar_volume_form_baire h2 hD) psi).
  have:=hBd0 D B hD hDB.
  rewrite [L^+n*B]mulrC -!mulrA.
  exact.
apply/eqP;rewrite -subr_eq0;apply/eqP.
apply:(slice_real_null (b:=(b+b)*`|C1+A0|)).
  by apply:mulr_ge0=>//;exact:normr_ge0.
move=>m.
have[hs0 hs1]:=@slice_greedy_scale_bound R (b+b) m hbb.
have[hLB hLm]:=@slice_law_greedy Phi b m hPhi hB.
have hErr y:
    `|-1*(-b*1+slice_greedy (fun y=>Phi y+b) (b+b) m y)+Phi y|<=
      slice_greedy_scale (b+b) m /\
    `|(-b*1+slice_greedy (fun y=>Phi y+b) (b+b) m y)-Phi y|<=
      slice_greedy_scale (b+b) m.
  have hz:0<=Phi y+b<=b+b.
    by have:=hB y;rewrite ler_norml=>/andP[l1 l2];apply/andP;split;lra.
  have/andP[e0 e1]:=@slice_greedy_error R Y (fun y=>Phi y+b) (b+b) m y hz.
  by rewrite !ler_norml;split;apply/andP;split;lra.
have hD:=slice_bounded_baire_linear (-1) hLB hPhi.
have i1:=hBd _ _ hD (fun y=>(hErr y).1).
rewrite (slice_contraction_linear (-1) hLB hPhi) in i1.
have e1:value k (-1*:CP (fun y=>-b*1+slice_greedy (fun y=>Phi y+b) (b+b) m y)
    +CP Phi) psi=
    -1*value k (CP (fun y=>-b*1+slice_greedy (fun y=>Phi y+b) (b+b) m y))
      psi+value k (CP Phi) psi.
  exact:(linearP (ev psi) (-1) (CP (fun y=>-b*1+
    slice_greedy (fun y=>Phi y+b) (b+b) m y)) (CP Phi)).
rewrite e1 in i1.
have hlm:=(@slice_law_scalar
  (fun y=>-b*1+slice_greedy (fun y=>Phi y+b) (b+b) m y) _).1 hLm psi.
have hd:=real_total_integral_subtract hm hlm hMp.
have hBnd (x:UT):
    `|(-b*1+slice_greedy (fun y=>Phi y+b) (b+b) m (f (set_val x)))*
      pair psi x-Phi (f (set_val x))*pair psi x|<=
    slice_greedy_scale (b+b) m*`|1*pair psi x|.
  rewrite mul1r -mulrBl normrM.
  exact:(ler_wpM2r (normr_ge0 _) (hErr (f (set_val x))).2).
have i2:=slice_integral_uniform_bound hm hd hA0 hBnd.
have hx:`|value k (CP Phi) psi-value k Mult psi|<=
    slice_greedy_scale (b+b) m*`|C1+A0|.
  set v1:=value k (CP Phi) psi.
  set v2:=value k Mult psi.
  set v3:=value k (CP (fun y=>-b*1+slice_greedy (fun y=>Phi y+b) (b+b) m y))
    psi.
  have->:v1-v2=(-1*v3+v1)+(v3-v2).
    by rewrite mulN1r addrA (addrC (-v3)) addrNK.
  apply:(le_trans (ler_normD _ _));apply:(le_trans (lerD i1 i2)).
  by rewrite -mulrDr;apply:ler_wpM2l=>//;exact:ler_norm.
apply:(le_trans (ler_wpM2r (ler0n _ _) hx)).
by rewrite mulrAC;apply:ler_wpM2r=>//;exact:normr_ge0.
Qed.

End SliceRestrictionFunction.
