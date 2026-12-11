(** Federer (1969), 4.1.28, p. 386:
    complete (5) implies (4) by
    the printed construction eta=Theta times
    the actual orientation. Finite carrier
    extraction, Radon--Nikodym and the original
    density-one theorem derive every density
    identity inside the proof. Literal
    simplicity of a scalar zero-vector
    requires the separate positive-degree qualification. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import MeasureSplit
  ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ModuleQuotient ExteriorGrading ExteriorNorm AssociatedSubspace SimpleElementary
  AlternatingForms AlternatingPairing PairingLinear CurrentCoefficientNorms
  CurrentVectorCompleteness CurrentDomain CurrentSpaces CurrentMassSealed
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentOrientationSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentCompactOpenAmbientVariation CurrentNormalisedAmbientField
  RectifiableCurrentCharacterisationUP NormalisedRectifiableFiniteCarrier
  FiniteEuclideanAbsoluteContinuousDensity FiniteAbsolutelyContinuousMeasurability
  RectifiableCarrierMetricData FiniteWeightedCarrierMetricDensity
  PositiveWeightedApproximateTangents CurrentSimpleVectorEuclideanNorm
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourcePostcomposition
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureAbsoluteContinuity
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence MeasureLpMembershipUP TotalVectorNormIntegrability
  MeasureDensityUP MeasureDensity BorelRegularMeasureUP RadonBorelRegularity
  MeasurableFunctionUP MeasurableScalarVectorProduct SummableRealFunctionUP
  SummableRealNormed TotalScalarMeasurability CountablyMeasurableUP CountablyMeasurableBasic
  FiniteDensityTotalRealIntegral HausdorffMeasure HausdorffClosedCoverAgreement
  RectifiableSetUP MetricDensities MeasureApproximateTangentUP InnerOwnNormTopology
  PositiveMetricDensityCarrier MetricDensityOrientationField MeasureLpAlmostEquality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section NormalisedIntegerTangentDensity.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation IT:=(inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H:=( @hausdorff_measure R IT m).
Local Notation V:=(exterior_power X m).
Local Notation VN:=( @current_vector_mass R h2 n m).
Local Notation hVN:=( @current_vector_mass_real_norm R h2 n m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Variable T:@current_space R h2 n U hU m.
Hypothesis hCompact:@compact XT (@current_support R h2 n U hU m T).

(** Source for [integer_normalised_rectifiable_printed_witness]:
    the full original (5) to
    (4) implication of 4.1.28,
    p. 386, in positive degree.
    The only geometric input is
    original compact support. Finite mass,
    the actual representation and positive
    integer metric density are exactly
    the independent condition (5), not
    additional caller premises. *)
Theorem integer_normalised_rectifiable_printed_witness (hPositive : (0 < m)%N) :
  @is_integer_normalised_rectifiable_current R h2 n m U hU T ->
  exists hT : @is_integration_representable_current R h2 n m U hU T,
    let Gamma := @CurrentOpenAmbientVariation.value R h2 n m U hU T hT in
    let O := @CurrentOrientation.value R h2 n m U hU T hT in
    let D := @positive_metric_density_carrier R XT m Gamma in
    let eta := @metric_density_orientation_field R XT V m U Gamma O in
    measure_measurable H D /\ @is_measure_m_rectifiable R IT H m D /\
    D `<=` (@current_support R h2 n U hU m T) /\
    @is_measure_lp_function R X V VN hVN (measure_restrict H D) 1%R eta /\
    (forall phi, is_measure_integral (measure_restrict H D)
      (partial_function_source_postcompose eta (fun x v =>
        (pairing v (@current_test_value R h2 n U hU m phi x))%:E))
      (@current_value R h2 n U hU m T phi)%:E) /\
    measure_almost_everywhere_on H D [set x | exists v : V, exists q : nat,
      partial_function_graph eta x v /\ simple v /\ (0 < q)%N /\
      exterior_norm h2 (@euclidean_inner_productP R n) v = q%:R /\
      measure_approximate_tangent_cone hNX (measure_restrict H D) m x =
        [set z | FedererSimple.T v z]].
Proof.
move=>[hMass [hT [hGammaRect hOriginal]]].
pose Gamma:=@CurrentOpenAmbientVariation.value R h2 n m U hU T hT.
pose nu:=@NormalisedCurrent.measure R h2 n m U hU T hT.
pose O:=@CurrentOrientation.value R h2 n m U hU T hT.
pose hRepresentation:=@NormalisedCurrent.laws R h2 n m U hU T hT.
pose hNu:=distribution_representation_measure
  (normalised_distribution_representation_laws hRepresentation).
have hIntegerDensity:measure_almost_everywhere nu [set u:UT|
    exists q:nat,(0<q)%N /\
      partial_function_graph (@metric_density R XT m Gamma) (set_val u) (q%:R)%:E].
  apply:(measure_almost_everywhere_mono hNu _ hOriginal)
    =>u [v [q [_ [_ [hQ [hDensity _]]]]]].
  exists q;by split.
have[B [hBBorel [hBRect [hBSupport [hBAlmost [hForward hReverse]]]]]]:=
  @normalised_rectifiable_finite_carrier R h2 n m U hU T hCompact hT
    hMass hGammaRect hIntegerDensity.
have hH:=@hausdorff_measure_is_measure R IT m.
have hB:measure_measurable H B:=@borel_regular_borel_measurable R IT H hH
  (@hausdorff_measure_borel_regular R IT m) B hBBorel.
pose mu:=measure_restrict H B.
have[hMu [hMuBorel [hMuFinite [hSpherical hOne]]]]:=
  @rectifiable_carrier_metric_data R n m B hB hBRect.
have hGamma:=@current_open_ambient_variation_measure R h2 n m U hU T hT.
have hGammaBorel:=radon_borel_regular hGamma
  (@current_compact_open_ambient_variation_radon R h2 n m U hU T hT hCompact).
have hGammaFinite:(Gamma setT < +oo)%E.
  by rewrite /Gamma (@current_open_ambient_variation_total R h2 n m U hU T hT).
have[k [hK0 [hKLone [hDensity _]]]]:=
  @finite_euclidean_absolute_continuous_density R n mu Gamma
    hMu hMuBorel hMuFinite hGamma hGammaBorel hGammaFinite hForward.
have hDensityEquality:Gamma=measure_with_density mu (real_total_integrand k).
  apply:funext=>A;exact:measure_density_unique hDensity (measure_with_density_laws mu _) A.
have hMetricK:=@finite_weighted_carrier_metric_density R n m mu k
  hMu hMuBorel hMuFinite hKLone hK0 hOne.
rewrite -hDensityEquality in hMetricK.
have[d [hDMeas [hAction hActualOrientation]]]:=
  @current_normalised_ambient_field R h2 n m U hU T hT.
pose OriginalLift:=[set x:X|exists u:UT,set_val u=x /\
  exists v:V,exists q:nat,partial_function_graph O u v /\
    simple v /\ (0<q)%N /\
    partial_function_graph (@metric_density R XT m Gamma) x (q%:R)%:E /\
    measure_approximate_tangent_cone hNX Gamma m x=[set z|FedererSimple.T v z]].
have hOriginalLift:measure_almost_everywhere Gamma OriginalLift.
  change (Gamma (~` OriginalLift)=0%E).
  rewrite /Gamma ((@CurrentOpenAmbientVariation.laws R h2 n m U hU T hT) (~` OriginalLift)).
  apply:(measure_null_subset hNu _ hOriginal)=>u hNot hAt.
  apply:hNot;exists u;by split.
pose Geometry:=[set x:X|exists q:nat,simple (d x) /\ (0<q)%N /\
  partial_function_graph (@metric_density R XT m Gamma) x (q%:R)%:E /\
  measure_approximate_tangent_cone hNX Gamma m x=[set z|FedererSimple.T (d x) z] /\
  VN (d x) = 1].
have hGeometryGamma:measure_almost_everywhere Gamma Geometry.
  apply:(measure_almost_everywhere_mono hGamma _
    (measure_almost_everywhere_and hGamma hActualOrientation hOriginalLift))
    =>x [[u [hUValue [hOrient hUnit]]] [u' [hUValue' [v [q [hV [hSimple [hQ [hMetric hTangent]]]]]]]]].
  have hSame:u'=u:=val_inj (eq_trans hUValue' (esym hUValue)).
  subst u'.
  have hVValue:v=d x:=partial_function_single_valued hV hOrient.
  rewrite hVValue in hSimple hTangent.
  exists q; split; first exact hSimple.
  split; first exact hQ.
  split; first exact hMetric.
  split; first exact hTangent.
  exact hUnit.
have hGeometryMu:measure_almost_everywhere mu Geometry:=hReverse _ hGeometryGamma.
pose IntegerGeometry:=[set x:X|exists q:nat,simple (d x) /\ (0<q)%N /\
  k x=q%:R /\
  measure_approximate_tangent_cone hNX Gamma m x=[set z|FedererSimple.T (d x) z] /\
  VN (d x) = 1].
have hInteger:measure_almost_everywhere mu IntegerGeometry.
  apply:(measure_almost_everywhere_mono hMu _
    (measure_almost_everywhere_and hMu hGeometryMu hMetricK))
    =>x [[q [hSimple [hQ [hMetric [hTangent hUnit]]]]] hKMetric].
  have hSame:(k x)%:E=(q%:R)%:E:=partial_function_single_valued hKMetric hMetric.
  have hKValue:k x=q%:R := EFin_inj hSame.
  exists q; split; first exact hSimple.
  split; first exact hQ.
  split; first exact hKValue.
  by split.
have hLower:measure_almost_everywhere mu [set x|1<=k x].
  apply:(measure_almost_everywhere_mono hMu _ hInteger)=>x [q [_ [hQ [hValue _]]]].
  change (is_true (1 <= k x)); by rewrite hValue ler1n.
have[a hKIntegral]:=hKLone.
have hTangents:=@positive_weighted_approximate_tangents R X NX hNX m mu Gamma k
  hMu hGamma hMuBorel hGammaBorel hMuFinite hGammaFinite hSpherical
  hDensity hKIntegral.1 hK0 hLower.
have hSeparable:=@current_multivector_mass_separable R h2 n m.
have hDMu:=@finite_absolutely_continuous_norm_measurable R XT V VN hVN
  mu Gamma d hMu hMuBorel hGamma hGammaBorel hGammaFinite hReverse hSeparable hDMeas.
have hKReal:=total_scalar_real_measurable hMu
  (real_integrand_measurable_scalar_norm hMu hKIntegral.1).
pose g:=fun x:X=>k x*:d x.
have hGMeas:=@measurable_scalar_vector_product R XT V VN hVN mu hMu k d
  hSeparable hKReal hDMu.
have hNormAlmost:measure_almost_equal mu (real_total_integrand k)
    (real_total_integrand (fun x=>VN (g x))).
  apply:(measure_almost_everywhere_mono hMu _ hInteger)
    =>x [q [_ [_ [_ [_ hUnit]]]]].
  exists (k x)%:E;split;first by apply/real_total_integrand_graph.
  apply/real_total_integrand_graph.
  by rewrite /g (real_seminorm_scale hVN.1) (ger0_norm (hK0 x)) hUnit mulr1.
have hNormIntegral:=measure_integral_almost_equal hMu hKIntegral hNormAlmost.
have hGLone:=@total_vector_lone_from_norm_integral R XT V VN hVN mu hMu g a
  hSeparable hGMeas hNormIntegral.
have hFiniteDensity:measure_almost_everywhere mu [set x|exists r:R,0<=r /\
    partial_function_graph (real_total_integrand k) x r%:E].
  apply:(measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=>x _.
  exists (k x);split;first exact:hK0.
  by apply/real_total_integrand_graph.
have hCount:measure_countably_measurable Gamma setT.
  exact:finite_measurable_set_countably_measurable (measure_measurable_whole hGamma) hGammaFinite.
have hGAction phi:is_measure_integral mu
    (partial_function_source_postcompose (partial_function_total g)
      (fun x v=>(pairing v (@current_test_value R h2 n U hU m phi x))%:E))
    (@current_value R h2 n U hU m T phi)%:E.
  pose f:=fun x=>pairing (d x) (@current_test_value R h2 n U hU m phi x).
  have hWeighted:=(@finite_density_total_real_integral_iff R XT mu Gamma k f
    hMu hMuBorel hGammaBorel hDensity hKIntegral.1 hFiniteDensity hCount _).1 (hAction phi).
  apply:(measure_integral_graph_equivalent _ hWeighted)=>x z.
  rewrite real_total_integrand_graph partial_function_source_postcompose_graph.
  have hPair : pairing (g x) (@current_test_value R h2 n U hU m phi x) =
      f x * k x.
    change (pairing_left (@current_test_value R h2 n U hU m phi x)
      (k x *: d x) = f x * k x).
    rewrite linearZ.
    change (k x * f x = f x * k x).
    exact: mulrC.
  split.
  - move=> hValue; exists (g x); split; first reflexivity.
    by rewrite hPair.
  - move=> [v [hV hValue]].
    change (g x = v) in hV.
    by rewrite -hV hPair in hValue.
have hGeometry:measure_almost_everywhere mu [set x|
    exists v:V,exists q:nat,partial_function_graph (partial_function_total g) x v /\
      simple v /\ (0<q)%N /\
      exterior_norm h2 (@euclidean_inner_productP R n) v=q%:R /\
      measure_approximate_tangent_cone hNX mu m x=[set z|FedererSimple.T v z]].
  apply:(measure_almost_everywhere_mono hMu _
    (measure_almost_everywhere_and hMu hInteger hTangents))
    =>x [[q [hSimple [hQ [hKValue [hTangent hUnit]]]]] hTangentEquality].
  have hSimpleG:simple (g x):=@simple_scale R X m (d x) (k x) hPositive hSimple.
  have hKPositive:0<k x by rewrite hKValue ltr0n.
  have hKNonzero:k x!=0 := lt0r_neq0 hKPositive.
  have hAssociated:[set z|FedererSimple.T (g x) z]=[set z|FedererSimple.T (d x) z].
    apply:funext=>z;apply:propext.
    exact:(@associated_scale_nonzero R X m (d x) (k x) hKNonzero z).
  exists (g x),q;split;first reflexivity.
  split;first exact:hSimpleG.
  split;first exact:hQ.
  split.
  - rewrite -(@current_simple_vector_euclidean_norm R h2 n m (g x) (fun _=>hSimpleG)).
    by rewrite /g (real_seminorm_scale hVN.1) (ger0_norm (hK0 x)) hUnit mulr1 hKValue.
  - exact:eq_trans hTangentEquality (eq_trans hTangent (esym hAssociated)).
pose D := @positive_metric_density_carrier R XT m Gamma.
pose eta := @metric_density_orientation_field R XT V m U Gamma O.
have hAlmostD : measure_almost_everywhere mu D.
  apply: (measure_almost_everywhere_mono hMu _
    (measure_almost_everywhere_and hMu hInteger hMetricK)) =>
      x [[q [_ [hq [hk _]]]] hx].
  exists (k x)%:E; split; first exact hx.
  by rewrite lte_fin hk ltr0n.
have hEqualH : @hausdorff_measure R XT m = H.
  apply: funext => A; exact: (@inner_own_norm_hausdorff R X
    (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m A).
have hBMu : measure_measurable Gamma B.
  apply: (@borel_regular_borel_measurable R XT Gamma hGamma hGammaBorel B).
  exact: (inner_own_norm_borel_iff (@euclidean_inner_productP R n) B).1 hBBorel.
have hLaw := @positive_metric_density_carrier_restriction R XT m Gamma B
  hGamma hGammaBorel hGammaFinite hBMu hBAlmost.
rewrite hEqualH in hLaw.
have [hD hRestr] := hLaw hB hAlmostD.
have hDSupport : D `<=` (@current_support R h2 n U hU m T).
  apply: (@positive_metric_density_carrier_closed_support R XT m Gamma _ hGamma
    (compact_closed (@metric_hausdorff R XT) hCompact)).
  exact: (@current_open_ambient_variation_carried R h2 n m U hU T hT).
have hSame : measure_almost_equal mu (partial_function_total g) eta.
  apply: (measure_almost_everywhere_mono hMu _
    (measure_almost_everywhere_and hMu hMetricK (hReverse _ hActualOrientation))) =>
      x [ht [u [hu [ho _]]]].
  exists (g x); split; first reflexivity.
  apply/metric_density_orientation_field_graph.
  exists u, (k x), (d x); split; first exact hu.
  split; first exact ht.
  split; first exact ho.
  reflexivity.
have hEtaLp := @measure_lp_function_almost_equal R X V VN hVN mu hMu 1
  (partial_function_total g) eta hGLone hSame.
have hEtaAction phi : is_measure_integral mu
    (partial_function_source_postcompose eta (fun x v =>
      (pairing v (@current_test_value R h2 n U hU m phi x))%:E))
    (@current_value R h2 n U hU m T phi)%:E.
  apply: (measure_integral_almost_equal hMu (hGAction phi)).
  apply: (measure_almost_everywhere_mono hMu _ hSame) => x [v [hgv hev]].
  exists (pairing v (@current_test_value R h2 n U hU m phi x))%:E.
  split; apply/partial_function_source_postcompose_graph; exists v; by split.
have hEtaGeometry : measure_almost_everywhere mu [set x |
    exists v : V, exists q : nat, partial_function_graph eta x v /\
      simple v /\ (0 < q)%N /\
      exterior_norm h2 (@euclidean_inner_productP R n) v = q%:R /\
      measure_approximate_tangent_cone hNX mu m x = [set z | FedererSimple.T v z]].
  apply: (measure_almost_everywhere_mono hMu _
    (measure_almost_everywhere_and hMu hGeometry hSame)) =>
      x [[v [q [hgv hRest]]] [w [hgw hew]]].
  have evw : v = w := partial_function_single_valued hgv hgw.
  exists v,q; split; last exact hRest.
  by rewrite evw.
exists hT; split; first exact hD.
split; first exact: (@measure_rectifiable_equal_restriction R IT H m B D hRestr hBRect).
split; first exact hDSupport.
split; first by rewrite hRestr.
split; first by move=> phi; rewrite hRestr; exact: hEtaAction phi.
change (measure_almost_everywhere (measure_restrict H D) [set x |
  exists v : V, exists q : nat, partial_function_graph eta x v /\
    simple v /\ (0 < q)%N /\
    exterior_norm h2 (@euclidean_inner_productP R n) v = q%:R /\
    measure_approximate_tangent_cone hNX (measure_restrict H D) m x =
      [set z | FedererSimple.T v z]]).
by rewrite hRestr; exact hEtaGeometry.
Qed.

(** Source for [integer_normalised_rectifiable_tangent_density]: the
    implication from (5) to (4) in Federer 4.1.28, p. 386. Use the
    positive-density set and the product field specified in the last line. *)
Theorem integer_normalised_rectifiable_tangent_density (hPositive:(0<m)%N):
  @is_integer_normalised_rectifiable_current R h2 n m U hU T->
  @is_integer_tangent_density_current R h2 n m U hU T.
Proof.
move=> hP.
have [hT [hB [hRect [hSupport [hLp [hAction hGeometry]]]]]] :=
  integer_normalised_rectifiable_printed_witness hPositive hP.
exists (@positive_metric_density_carrier R XT m
  (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT)).
split; first exact hB.
split; first exact hRect.
split; first exact hSupport.
exists (@metric_density_orientation_field R XT V m U
  (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT)
  (@CurrentOrientation.value R h2 n m U hU T hT)).
split; first exact hLp.
by split.
Qed.
End NormalisedIntegerTangentDensity.
