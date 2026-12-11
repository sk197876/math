(** Federer (1969), 4.3.2 (2), pp. 438-439: the second and third
    conclusions of (2).

    "If M(T) < infinity, then ... integral |Phi(y)| M<T,f,y> dL^n y =
    M[T restricted f^# (Phi ^ Omega)] <= [Lip(f|K)]^n ||T|| (|Phi| o
    f)", for every bounded real valued Baire function Phi on R^n.

    Federer's proof, p. 439: "integral^* |Phi(y)| M<T,f,y> dL^n y <= ...
    = M[T restricted f^# (Phi ^ Omega)] by virtue of 2.9.7 and 2.4.18;
    on the other hand (1) implies [T restricted f^# (Phi ^ Omega)](psi)
    <= integral_* |Phi(y)| M<T,f,y> dL^n y for every psi with M(psi) <=
    1; combining these inequalities we obtain the second conclusion".

    Route (divergence at one step).  The lower bound is Federer's.  The
    upper bound is Federer's for Phi = 1 (SlicePropertiesImageMass.v:
    the upper integral of M<T,f,y> is at most M(T restricted f^#
    Omega), by 2.9.7).  For general Phi the identity integral |Phi| d
    f# ||T restricted f^# Omega|| = M[T restricted f^# (Phi ^ Omega)]
    (2.4.18 and 4.1.7) is replaced by the following argument, which
    uses only the lower bound and the case Phi = 1: with b > sup |Phi|,
    integral^* |Phi| M<T,f,.> <= integral^* b M<T,f,.> - integral_* (b
    - |Phi|) M<T,f,.> <= b M(S) - M[T restricted f^# ((b - |Phi|) ^
    Omega)] <= M[T restricted f^# (|Phi| ^ Omega)] (2.4.3 and the
    subadditivity of M), and M[T restricted f^# (|Phi| ^ Omega)] = M[T
    restricted f^# (Phi ^ Omega)] by the first conclusion of (2) and the
    variation formula of 4.1.7, p. 358.

    The integral is stated by its upper and lower integrals (2.4.2):
    both equal M[T restricted f^# (Phi ^ Omega)].  The L^n measurability
    of y |-> M<T,f,y>, which the integral of 2.4.2 also records, is not
    proved here. *)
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
  MeasureConullZeroIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_real_scale_graph]: c times the real function g,
    as a partial function into the extended real line, Federer 2.4.3
    (5), p. 82, used in 4.3.2, p. 439.  Supporting lemma. *)
Lemma slice_real_scale_graph (R:realType) (X:Type) (c:R) (g:X->R):
  partial_extended_function_scale c (real_total_integrand g)=
  real_total_integrand (fun x=>c*g x).
Proof.
apply:partial_function_graph_extensionality=>x y;split.
  move=>[z [/real_total_integrand_graph <- <-]].
  by apply/real_total_integrand_graph;rewrite EFinM.
move=>/real_total_integrand_graph <-;exists (g x)%:E.
by split;[exact/real_total_integrand_graph|rewrite EFinM].
Qed.

(** Source for [slice_real_negate_graph]: -g for a real function g,
    Federer 2.4.3 (1), p. 81, used in 4.3.2, p. 439.  Supporting
    lemma. *)
Lemma slice_real_negate_graph (R:realType) (X:Type) (g:X->R):
  partial_extended_function_negate (real_total_integrand g)=
  real_total_integrand (fun x=>-g x).
Proof.
apply:partial_function_graph_extensionality=>x y;split.
  move=>[z [/real_total_integrand_graph <- <-]].
  by apply/real_total_integrand_graph;rewrite EFinN.
move=>/real_total_integrand_graph <-;exists (g x)%:E.
by split;[exact/real_total_integrand_graph|rewrite EFinN].
Qed.

(** Source for [slice_fine_combination]: the real form of the mass
    inequality c M(S) <= M(P1) + M(P2) between finite masses, used in
    Federer 4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_fine_combination (R:realType) (c:R) (a1 a2 a3 : \bar R):
  0<c->a1 \is a fin_num->a2 \is a fin_num->a3 \is a fin_num->
  (c%:E*a1<=a2+a3)%E->c*fine a1<=fine a2+fine a3.
Proof.
by move=>hc h1 h2 h3;rewrite -lee_fin EFinM EFinD !fineK.
Qed.

(** Source for [slice_real_chain]: the final real inequality of the
    combination in Federer 4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_real_chain (R:realType) (u a m1 m2 l:R):
  u<=a->a<=m1+m2->m2<=l->u+-l<=m1.
Proof. by move=>*;lra. Qed.

(** Source for [slice_real_add_graph]: g + h for real functions g and
    h, Federer 2.4.3 (6), p. 82, used in 4.3.2, p. 439.  Supporting
    lemma. *)
Lemma slice_real_add_graph (R:realType) (X:Type) (g h:X->R):
  partial_extended_function_add (real_total_integrand g)
    (real_total_integrand h)=real_total_integrand (fun x=>g x+h x).
Proof.
apply:partial_function_graph_extensionality=>x y;split.
  move=>[[a b] [[/= /real_total_integrand_graph <-
    /real_total_integrand_graph <-] [_ <-]]].
  by apply/real_total_integrand_graph;rewrite EFinD.
move=>/real_total_integrand_graph <-;exists ((g x)%:E,(h x)%:E).
split;first by split;exact/real_total_integrand_graph.
by split=>//;rewrite /= EFinD.
Qed.

Section SliceMassIdentity.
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
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation CP Phi:=(contraction T hT (PhiOmega Phi)).
Local Notation bb Phi:=(is_slice_bounded_baire_function Phi).
Local Notation eta:=(@NormalisedCurrent.auxiliary_density R h2 N k U hU S hS).
Local Notation VN:=(@current_vector_mass R h2 N k).
Local Notation sm y:=(fine (M k (slice T hT y))).
Local Notation rt g:=(real_total_integrand g).

(** Source for [slice_bounded_baire_abs]: |Phi| is a bounded real
    valued Baire function with Phi, Federer 2.2.15, p. 70, as used for
    |Phi| in 4.3.2 (2), p. 438.  Supporting lemma. *)
Lemma slice_bounded_baire_abs (Phi:Y->R):bb Phi->bb (fun y=>`|Phi y|).
Proof.
move=>[hB [b [hb hBd]]];split;last by exists b;split=>// y;rewrite normr_id.
have hc:continuous (fun c:real_line_metric R=>(`|c| : real_line_metric R)).
  apply:(@metric_fixed_lipschitz_continuous R (real_line_metric R)
    (real_line_metric R) _ 1 ler01)=>x y.
  change (is_true (Num.norm (Num.norm x-Num.norm y)<=1*Num.norm (x-y))).
  by rewrite mul1r ler_dist_dist.
exact:(baire_continuous_postcomposition hc hB).
Qed.

(** Source for [slice_contraction_finite]: "M(T restricted f^# phi) <
    infinity" for phi = Phi ^ Omega, Federer 4.3.1, p. 436, used in
    4.3.2 (2), p. 439.  Supporting lemma. *)
Lemma slice_contraction_finite (Phi:Y->R):bb Phi->(M k (CP Phi)< +oo)%E.
Proof.
move=>hPhi;have[b [hb hBd]]:=hPhi.2.
have[c [_ hc]]:=current_finite_mass_value hFin.
have hBound y:AN (PhiOmega Phi y)<=b.
  rewrite /slice_scalar_volume_form (real_seminorm_scale hAN.1).
  rewrite -[b]mulr1 ler_pM ?normr_ge0 ?hBd//.
    exact:(real_seminorm_nonnegative hAN.1).
  exact:map_slice_volume_form_comass.
apply:(le_lt_trans (federer_4_3_1_mass_estimate hLocal hLeast hFlat hT hc
  (slice_scalar_volume_form_baire h2 hPhi) hBound)).
exact:ltry.
Qed.

(** Source for [slice_contraction_mass_density]: M[T restricted f^#
    (Phi ^ Omega)] = ||S||(|Phi o f| ||vec S||) with S = T restricted
    f^# Omega, from the first conclusion of 4.3.2 (2), p. 438, and the
    variation formula ||S restricted g|| = ||S|| restricted |g| of
    4.1.7, p. 358 (as a density measure).  Supporting lemma. *)
Lemma slice_contraction_mass_density (Phi:Y->R):bb Phi->
  M k (CP Phi)=measure_with_density mu
    (rt (fun x:UT=>VN ((Phi (f (set_val x)):R^o)*:eta x))) setT.
Proof.
move=>hPhi.
have hBase:=normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 N k U hU S hS).
have hm:=distribution_representation_measure hBase.
have hr:=distribution_representation_radon hBase.
have[b [hb hB]]:=hPhi.2.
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
have hMult:=(@CurrentMeasurableMultiplier.laws R h2 N k k U hU
  R^o _ _ (@scalar_norm_separable R) _
  (@current_density_scalar_multiplication_bounded R h2 N k) S hS _
  hField).1.
have hLaw:=federer_4_3_2_2_restriction hLeast hR hFlat hFin hS hPhi.
have->:CP Phi=Mult:=current_measurable_multiplier_unique hLaw hMult.
have hRep:=@current_measurable_multiplier_representation R h2 N k k
  U hU R^o (fun a:R^o=>`|a|) (@scalar_absolute_value_norm R)
  (@scalar_norm_separable R) (fun z (a:R^o)=>a*:z)
  (@current_density_scalar_multiplication_bounded R h2 N k)
  S hS _ hField.
have hFieldO:=conj (distribution_representation_weak_measurable hRep)
  (distribution_representation_compact_norm hRep).
have hRepM:rep k Mult:=ex_intro _ _ (ex_intro _ _ hRep).
rewrite (current_represented_mass_total hRepM).
by rewrite (current_represented_original_variation hm hr hFieldO hRep hRepM).
Qed.

(** Source for [slice_contraction_mass_abs]: M[T restricted f^# (|Phi|
    ^ Omega)] = M[T restricted f^# (Phi ^ Omega)], Federer 4.3.2 (2),
    p. 439 ("||Phi ^ Omega|| = |Phi|"), from
    slice_contraction_mass_density.  Supporting lemma. *)
Lemma slice_contraction_mass_abs (Phi:Y->R):bb Phi->
  M k (CP (fun y=>`|Phi y|))=M k (CP Phi).
Proof.
move=>hPhi.
apply:(eq_trans (slice_contraction_mass_density
  (slice_bounded_baire_abs hPhi))).
apply:(eq_trans _ (esym (slice_contraction_mass_density hPhi))).
congr measure_with_density;congr real_total_integrand;apply:funext=>x.
have hV:=(@current_vector_mass_real_norm R h2 N k).1.
by rewrite !(real_seminorm_scale hV) normr_id.
Qed.

(** Source for [slice_contraction_constant]: T restricted f^# (c ^
    Omega) = c (T restricted f^# Omega), Federer 4.3.2 (1), p. 438
    (linearity in Phi).  Supporting lemma. *)
Lemma slice_contraction_constant (c:R):CP (fun _=>c)=c*:S.
Proof.
have hK a:bb (fun _:Y=>a).
  split;first exact:baire_real_constant.
  by exists `|a|;split=>//.
have h0:=slice_contraction_linear hLocal hT 1 (hK 0) (hK 0).
have hE0:(fun _:Y=>1*0+0)=(fun _:Y=>0:R) by apply:funext=>y;rewrite mul1r addr0.
rewrite hE0 scale1r in h0.
have hZ:CP (fun _=>0)=0.
  have:CP (fun _=>0)-CP (fun _=>0)=CP (fun _=>0)+CP (fun _=>0)-CP (fun _=>0).
    by rewrite -h0.
  by rewrite subrr addrK=><-.
have h1:=slice_contraction_linear hLocal hT c (hK 1) (hK 0).
have hE1:(fun _:Y=>c*1+0)=(fun _:Y=>c) by apply:funext=>y;rewrite mulr1 addr0.
rewrite hE1 hZ addr0 in h1;rewrite h1.
have hE:PhiOmega (fun _:Y=>1)=(fun _:Y=>Omega).
  by apply:funext=>y;rewrite /slice_scalar_volume_form scale1r.
by rewrite hE.
Qed.

(** Source for [slice_contraction_mass_lower]: "(1) implies [T
    restricted f^# (Phi ^ Omega)](psi) <= integral_* |Phi(y)| M<T,f,y>
    dL^n y for every psi in D^(m-n)(U) with M(psi) <= 1", Federer
    4.3.2 (2), p. 439, hence M[T restricted f^# (Phi ^ Omega)] <=
    integral_* |Phi(y)| M<T,f,y> dL^n y (the integrand is taken with
    the real value of M<T,f,y>, which is finite for L^n almost all y).
    Supporting lemma. *)
Lemma slice_contraction_mass_lower (Phi:Y->R):bb Phi->
  (M k (CP Phi)<=
    measure_lower_integral Leb (rt (fun y=>(`|Phi y| * sm y)%R)))%E.
Proof.
move=>hPhi.
have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
have hLm:=derivation_measure_law (derivation_context_measure hCtx).
apply:(extended_supremum_least (@CurrentMass.laws R h2 N k U hU (CP Phi))).
move=>z [psi [hpsi <-]].
have hI:=federer_4_3_2_1 hLocal hT psi hPhi.
rewrite (measure_lower_integral_unique hI.2.2
  (measure_lower_integral_specification Leb _)).
apply:measure_lower_integral_monotone=>//.
apply:(measure_almost_everywhere_mono hLeb _
  (slice_mass_image_density hLeast hR hFlat hFin hS)).
move=>y [t [_ [_ [_ hM]]]].
exists (Phi y*value k (slice T hT y) psi)%:E,(`|Phi y| * sm y)%:E.
split;first exact/real_total_integrand_graph.
split;first exact/real_total_integrand_graph.
have hA:=current_mass_unit_absolute (slice T hT y) hpsi.
have hF:M k (slice T hT y) \is a fin_num.
  rewrite ge0_fin_numE ?current_mass_nonnegative//.
  exact:(le_lt_trans hM (ltry _)).
rewrite lee_fin;apply:(le_trans (ler_norm _));rewrite normrM.
apply:ler_wpM2l=>//;rewrite -lee_fin fineK//.
Qed.

(** Source for [slice_mass_integral_upper]: "integral^* |Phi(y)|
    M<T,f,y> dL^n y <= ... = M[T restricted f^# (Phi ^ Omega)]",
    Federer 4.3.2 (2), p. 439, with the real value of M<T,f,y>.
    Supporting theorem; the argument replacing 2.4.18 is in the
    header. *)
Theorem slice_mass_integral_upper (Phi:Y->R):bb Phi->
  (measure_upper_integral Leb (rt (fun y=>(`|Phi y| * sm y)%R))<=
    M k (CP Phi))%E.
Proof.
move=>hPhi.
have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
have hLm:=derivation_measure_law (derivation_context_measure hCtx).
have hAE:=slice_mass_image_density hLeast hR hFlat hFin hS.
have[b [hb hBd]]:=hPhi.2.
have hc:0<b+1 by lra.
pose Psi:=fun y=>b+1-`|Phi y|.
have hPsi0 y:0<=Psi y by have:=hBd y;rewrite /Psi;lra.
have hPsib y:Psi y<=b+1 by have:=normr_ge0 (Phi y);rewrite /Psi;lra.
have hbbA:=slice_bounded_baire_abs hPhi.
have hK a:bb (fun _:Y=>a).
  split;first exact:baire_real_constant.
  by exists `|a|;split=>//.
have hbbPsi:bb Psi.
  have h:=slice_bounded_baire_linear (-1) hbbA (hK (b+1)).
  have->:Psi=(fun y=>-1*`|Phi y|+(b+1)) by apply:funext=>y;rewrite /Psi;lra.
  exact:h.
have hsm0 y:0<=sm y by apply:fine_ge0;exact:current_mass_nonnegative.
have hFS:(M k S< +oo)%E.
  have h:=slice_contraction_finite (hK 1).
  by rewrite slice_contraction_constant scale1r in h.
have hF1:=slice_contraction_finite hbbA.
have hF2:=slice_contraction_finite hbbPsi.
have hfn P:(M k P< +oo)%E->M k P \is a fin_num.
  by move=>hP;rewrite ge0_fin_numE ?current_mass_nonnegative.
(* the mass inequality (b+1) M(S) <= M(CP |Phi|) + M(CP Psi) *)
have hSub:(b+1)*fine (M k S)<=fine (M k (CP (fun y=>`|Phi y|)))+
    fine (M k (CP Psi)).
  have hLin:CP (fun _=>b+1)=CP (fun y=>`|Phi y|)+CP Psi.
    rewrite -[CP (fun y=>`|Phi y|)]scale1r.
    rewrite -(slice_contraction_linear hLocal hT 1 hbbA hbbPsi).
    by congr (contraction T hT (PhiOmega _));apply:funext=>y;rewrite /Psi;lra.
  rewrite slice_contraction_constant in hLin.
  have h:(M k ((b+1)%R*:S)<=
    M k (CP (fun y=>`|Phi y|%R))+M k (CP Psi))%E.
    by rewrite hLin;exact:current_mass_subadditive.
  rewrite (current_finite_mass_homogeneous _ hFS) (gtr0_norm hc) in h.
  exact:(slice_fine_combination hc (hfn _ hFS) (hfn _ hF1) (hfn _ hF2) h).
(* the upper integral of the real value of M<T,f,y> *)
have hU1:(measure_upper_integral Leb (rt (fun y=>sm y))<=M k S)%E.
  apply:(le_trans _ (slice_mass_upper_integral_image hLeast hR hFlat hFin
    hS)).
  apply:measure_upper_integral_monotone=>//.
  apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y [t [_ [_ [_ hM]]]].
  exists (sm y)%:E,(M k (slice T hT y)).
  split;first exact/real_total_integrand_graph.
  split=>//;rewrite fineK// ge0_fin_numE ?current_mass_nonnegative//.
  exact:(le_lt_trans hM (ltry _)).
pose u1:=measure_upper_integral Leb (rt (fun y=>((b+1)*sm y)%R)).
pose lw:=measure_lower_integral Leb (rt (fun y=>(Psi y * sm y)%R)).
pose u2:=measure_upper_integral Leb (rt (fun y=>(-(Psi y * sm y))%R)).
have hu1:(u1<=((b+1)*fine (M k S))%:E)%E.
  rewrite /u1 -slice_real_scale_graph measure_upper_integral_positive_scale//.
  rewrite EFinM (fineK (hfn _ hFS)).
  by apply:lee_wpmul2l=>//;rewrite lee_fin ltW.
have hu10:(0<=u1)%E.
  apply:measure_upper_integral_nonnegative=>//.
  apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y _.
  exists ((b+1)*sm y)%:E;split;first exact/real_total_integrand_graph.
  by rewrite lee_fin;apply:mulr_ge0;[exact:ltW|exact:hsm0].
have hL2:(M k (CP Psi)<=lw)%E.
  have h:=slice_contraction_mass_lower hbbPsi.
  have hE:(fun y=>(`|Psi y| * sm y)%R)=(fun y=>(Psi y * sm y)%R).
    by apply:funext=>y;rewrite ger0_norm.
  by rewrite hE in h.
have hlwu:(lw<=u1)%E.
  apply:(le_trans (measure_lower_integral_le_upper hLm _)).
  apply:measure_upper_integral_monotone=>//.
  apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y _.
  exists (Psi y * sm y)%:E,((b+1)*sm y)%:E.
  split;first exact/real_total_integrand_graph.
  split;first exact/real_total_integrand_graph.
  by rewrite lee_fin;apply:(ler_wpM2r (hsm0 y));exact:hPsib.
have hlw0:(0<=lw)%E.
  by apply:(le_trans _ hL2);exact:current_mass_nonnegative.
have hu1F:u1 \is a fin_num.
  by rewrite ge0_fin_numE//;exact:(le_lt_trans hu1 (ltry _)).
have hlwF:lw \is a fin_num.
  rewrite ge0_fin_numE//;apply:(le_lt_trans hlwu).
  by rewrite -ge0_fin_numE.
have hu2:u2=(-fine lw)%:E.
  rewrite /u2 -slice_real_negate_graph EFinN fineK//.
  by rewrite /lw measure_lower_integral_negation// oppeK.
have hAdd:extended_add u1 u2=Some ((fine u1+-fine lw)%:E).
  by rewrite hu2 -[u1](fineK hu1F) /extended_add /= EFinD.
have hS2:=measure_upper_integral_subadditive hLm hAdd (ltry _).
rewrite slice_real_add_graph in hS2.
have hE:(fun x=>((b+1)*sm x+-(Psi x * sm x))%R)=
    (fun y=>(`|Phi y| * sm y)%R).
  by apply:funext=>y;rewrite /Psi mulrBl opprB addrC subrK.
rewrite hE in hS2;apply:(le_trans hS2).
rewrite -(slice_contraction_mass_abs hPhi).
rewrite -[M k (CP (fun y=>`|Phi y|))](fineK (hfn _ hF1)) lee_fin.
have h1:fine u1<=(b+1)*fine (M k S) by exact:(fine_le hu1F _ hu1).
have h2':=fine_le (hfn _ hF2) hlwF hL2.
exact:(slice_real_chain h1 hSub h2').
Qed.

(** Source for [slice_mass_integral_identity]: "integral |Phi(y)|
    M<T,f,y> dL^n y = M[T restricted f^# (Phi ^ Omega)]", Federer
    4.3.2 (2), p. 438, second conclusion: the upper and lower integrals
    (2.4.2) of |Phi(y)| M<T,f,y> both equal M[T restricted f^# (Phi ^
    Omega)] ("combining these inequalities", p. 439).  Supporting
    theorem (with the hypothesis hS). *)
Theorem slice_mass_integral_identity (Phi:Y->R):bb Phi->
  measure_upper_integral Leb (partial_function_total
    (fun y:YT=>(`|Phi y|%:E*M k (slice T hT y))%E))=M k (CP Phi) /\
  measure_lower_integral Leb (partial_function_total
    (fun y:YT=>(`|Phi y|%:E*M k (slice T hT y))%E))=M k (CP Phi).
Proof.
move=>hPhi.
have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
have hLm:=derivation_measure_law (derivation_context_measure hCtx).
have hAE:=slice_mass_image_density hLeast hR hFlat hFin hS.
pose G:=partial_function_total
  (fun y:YT=>(`|Phi y|%:E*M k (slice T hT y))%E).
pose H:=rt (fun y=>(`|Phi y| * sm y)%R).
have hE:measure_almost_everywhere Leb [set y|
    (`|Phi y|%:E*M k (slice T hT y))%E=(`|Phi y| * sm y)%:E].
  apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y [t [_ [_ [_ hM]]]].
  have hF:M k (slice T hT y) \is a fin_num.
    rewrite ge0_fin_numE;first exact:(le_lt_trans hM (ltry _)).
    exact:current_mass_nonnegative.
  change ((`|Phi y|%:E*M k (slice T hT y))%E=(`|Phi y| * sm y)%:E).
  by rewrite EFinM (fineK hF).
have hGH:measure_almost_everywhere Leb (partial_extended_le_locus G H).
  apply:(measure_almost_everywhere_mono hLeb _ hE)=>y hy.
  exists (`|Phi y|%:E*M k (slice T hT y))%E,(`|Phi y| * sm y)%:E.
  by split=>//;split;[exact/real_total_integrand_graph|rewrite hy].
have hHG:measure_almost_everywhere Leb (partial_extended_le_locus H G).
  apply:(measure_almost_everywhere_mono hLeb _ hE)=>y hy.
  exists (`|Phi y| * sm y)%:E,(`|Phi y|%:E*M k (slice T hT y))%E.
  by split;[exact/real_total_integrand_graph|split=>//;rewrite hy].
have hup:=slice_mass_integral_upper hPhi.
have hlo:=slice_contraction_mass_lower hPhi.
have hlu:=measure_lower_integral_le_upper hLm H.
have eU:measure_upper_integral Leb G=measure_upper_integral Leb H.
  apply/eqP;rewrite eq_le (measure_upper_integral_monotone hLm hGH).
  by rewrite (measure_upper_integral_monotone hLm hHG).
have eL:measure_lower_integral Leb G=measure_lower_integral Leb H.
  apply/eqP;rewrite eq_le (measure_lower_integral_monotone hLm hGH).
  by rewrite (measure_lower_integral_monotone hLm hHG).
rewrite /G in eU eL;rewrite eU eL.
split;apply/eqP;rewrite eq_le.
  by rewrite hup (le_trans hlo hlu).
by rewrite hlo (le_trans hlu hup).
Qed.

(** Source for [slice_mass_variation_bound]: "M[T restricted f^# (Phi
    ^ Omega)] <= [Lip(f|K)]^n ||T|| (|Phi| o f)", Federer 4.3.2 (2),
    p. 438, third conclusion, from ||T restricted f^# phi|| <=
    Lip(f|K)^n ||T|| restricted (||phi|| o f), 4.3.1, p. 436, and
    ||Phi ^ Omega|| = |Phi| ||Omega|| <= |Phi|; ||T|| (|Phi| o f) is
    the (upper) integral of |Phi o f| with respect to ||T||.
    Supporting theorem. *)
Theorem slice_mass_variation_bound (Phi:Y->R):bb Phi->
  (M k (CP Phi)<=(L^+n)%:E*measure_upper_integral (var (k+n) T hR)
    (rt (fun x:UT=>`|Phi (f (set_val x))|%R)))%E.
Proof.
move=>hPhi.
have hmT:=distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 N (k+n) U hU T hR)).
have[hRep hVar]:=federer_4_3_1_measure_estimate hLocal hR hFlat hFin hLeast
  (slice_scalar_volume_form_baire h2 hPhi).
rewrite (Prop_irrelevance hT (ex_intro _ K hFlat)).
rewrite (current_represented_mass_total hRep).
apply:(le_trans (hVar hRep setT)).
rewrite (measure_with_density_laws _ _ setT) /measure_subset_upper_integral.
have hL0:0<=L^+n:=exprn_ge0 _ (least_metric_lipschitz_bound hLeast).1.
have hLe:measure_almost_everywhere (var (k+n) T hR)
    (partial_extended_le_locus (partial_function_zero_extension
      (0:extended_real_line R) setT
      (rt (fun x:UT=>L^+n*AN (PhiOmega Phi (f (set_val x))))))
    (rt (fun x:UT=>L^+n*`|Phi (f (set_val x))|))).
  apply:(measure_almost_everywhere_mono hmT _
    (measure_almost_everywhere_true hmT))=>x _.
  exists (L^+n*AN (PhiOmega Phi (f (set_val x))))%:E,
    (L^+n*`|Phi (f (set_val x))|)%:E.
  split;first by apply/partial_function_zero_extension_on=>//;
    exact/real_total_integrand_graph.
  split;first exact/real_total_integrand_graph.
  rewrite lee_fin;apply:ler_wpM2l=>//.
  rewrite /slice_scalar_volume_form (real_seminorm_scale hAN.1).
  rewrite -[X in _<=X]mulr1;apply:ler_wpM2l=>//.
  exact:map_slice_volume_form_comass.
apply:(le_trans (measure_upper_integral_monotone hmT hLe)).
have[hz|hp]:=eqVneq (L^+n) 0.
  have hZ:is_measure_integral (var (k+n) T hR)
      (rt (fun x:UT=>L^+n*`|Phi (f (set_val x))|)) 0.
    apply:measure_almost_zero_integral=>//.
    apply:(measure_almost_everywhere_mono hmT _
      (measure_almost_everywhere_true hmT))=>x _.
    by apply/real_total_integrand_graph;rewrite hz mul0r.
  rewrite -(measure_upper_integral_unique hZ.2.1
    (measure_upper_integral_specification _ _)).
  by rewrite hz mul0e.
have hpos:0<L^+n by rewrite lt0r hp.
rewrite -slice_real_scale_graph.
by rewrite measure_upper_integral_positive_scale.
Qed.

End SliceMassIdentity.

Section SliceMassEndpoint.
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
Local Notation CP Phi:=(contraction T hT (PhiOmega Phi)).
Local Notation rt g:=(real_total_integrand g).

(** Source for [federer_4_3_2_2_mass]: "If M(T) < infinity, then ...
    integral |Phi(y)| M<T,f,y> dL^n y = M[T restricted f^# (Phi ^
    Omega)] <= [Lip(f|K)]^n ||T|| (|Phi| o f)", Federer 4.3.2 (2),
    p. 438, second and third conclusions, for every bounded real valued
    Baire function Phi on R^n, T in F_(m,K)(U), m = k + n, L =
    Lip(f|K).  Direct formalisation; the integral is stated by its
    upper and lower integrals (2.4.2), which both equal M[T restricted
    f^# (Phi ^ Omega)], and ||T|| (|Phi| o f) by the upper integral of
    |Phi o f| with respect to ||T|| (see the header). *)
Theorem federer_4_3_2_2_mass (Phi:Y->R):is_slice_bounded_baire_function Phi->
  measure_upper_integral Leb (partial_function_total
    (fun y:YT=>(`|Phi y|%:E*M k (slice T hT y))%E))=M k (CP Phi) /\
  measure_lower_integral Leb (partial_function_total
    (fun y:YT=>(`|Phi y|%:E*M k (slice T hT y))%E))=M k (CP Phi) /\
  (M k (CP Phi)<=(L^+n)%:E*measure_upper_integral (var (k+n) T hR)
    (rt (fun x:UT=>`|Phi (f (set_val x))|%R)))%E.
Proof.
move=>hPhi.
have hS:=slice_volume_contraction_representable hLocal hLeast hR hFlat hFin hT.
have[hU' hL']:=slice_mass_integral_identity hLeast hR hFlat hFin hS hPhi.
do 2!split=>//.
exact:(slice_mass_variation_bound hLocal hLeast hR hFlat hFin hT hPhi).
Qed.

End SliceMassEndpoint.
