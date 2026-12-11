(** Federer (1969), 4.3.2 (1), p. 438: the integral formula for the
    slices.

    "Under the conditions of 4.3.1 the following statements hold for
    every bounded real valued Baire function Phi on R^n:
    (1) For every psi in D^(m-n)(U),
      integral Phi(y) <T,f,y>(psi) dL^n y = [T restricted f^# (Phi ^
      Omega)](psi)."
    Proof, p. 438: "[T restricted f^# (Phi ^ Omega)](psi) = integral
    (-1)^(n(m-n)) <xi_psi, Phi ^ Omega> dL^n y = integral Phi(y)
    (-1)^(n(m-n)) <xi_psi(y), Y_1 ^ ... ^ Y_n> dL^n y = integral
    Phi(y) <T,f,y>(psi) dL^n y."
    This file defines bounded real Baire functions on R^n, the form
    Phi ^ Omega, and proves (1) for every T in F_m(U), m = k + n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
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
  CurrentPointEvaluation MapSliceDensityMeasure MapSliceDefinition
  MapSliceExistence MapSliceLocalFlat SummableRealArithmetic
  MeasureIntegralAlmostEquality MeasureAlmostBasic BairePostcomposition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_real_total_almost_integral]: Federer 2.4.10,
    p. 85 (functions which agree almost everywhere have the same
    integral), used in 4.3.2, p. 438, where <T,f,y>(psi) equals
    (-1)^(n(m-n)) <xi_psi(y), Omega> for L^n almost all y.
    Supporting lemma. *)
Lemma slice_real_total_almost_integral (R:realType) (X:choiceType)
    (mu:set X->\bar R) (hm:is_measure mu) (g h:X->R) (a:(\bar R)):
  measure_almost_everywhere mu [set x|g x=h x]->
  is_measure_integral mu (real_total_integrand g) a->
  is_measure_integral mu (real_total_integrand h) a.
Proof.
move=>hE hI;apply:(measure_integral_almost_equal hm hI).
apply:(measure_almost_everywhere_mono hm _ hE)=>x hx.
by exists (g x)%:E;split;apply/real_total_integrand_graph;rewrite ?hx.
Qed.

Section SlicePropertiesIntegral.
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
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).

(** Source for [is_slice_bounded_baire_function]: "every bounded real
    valued Baire function Phi on R^n", Federer 4.3.2, p. 438.
    Definition: Phi is a Baire function (2.2.15) with values in the
    real line and |Phi| is bounded by a real number. *)
Definition is_slice_bounded_baire_function (Phi:Y->R):Prop:=
  @is_baire_function R YT (real_line_metric R)
    (fun y:YT=>(Phi y:real_line_metric R)) /\
  exists B:R,0<=B /\ forall y,`|Phi y|<=B.

(** Source for [slice_scalar_volume_form]: "Phi ^ Omega", Federer
    4.3.2, p. 438, with Omega = DY_1 ^ ... ^ DY_n of 4.3.1, p. 437.
    Definition: the n-form y |-> Phi(y) Omega on R^n. *)
Definition slice_scalar_volume_form (Phi:Y->R) (y:Y):A:=Phi y*:Omega.

(** Source for [slice_scalar_volume_form_baire]: Phi ^ Omega is a
    bounded Baire form, so that T restricted f^# (Phi ^ Omega) is
    defined by 4.3.1, p. 435; Federer 4.3.2, p. 438, with 2.2.15,
    p. 70.  Supporting lemma. *)
Lemma slice_scalar_volume_form_baire (Phi:Y->R):
  is_slice_bounded_baire_function Phi->
  is_map_slice_bounded_baire_form h2 (slice_scalar_volume_form Phi).
Proof.
move=>[hB [B [hB0 hBound]]];split.
  exact:(@baire_continuous_postcomposition R YT (real_line_metric R)
    (real_norm_metric_space hAN)
    (fun c=>(c*:Omega:real_norm_metric_space hAN))
    (@real_norm_metric_scalar_orbit_continuous R A AN hAN Omega) _ hB).
exists B;split=>// y.
rewrite /slice_scalar_volume_form (real_seminorm_scale hAN.1).
rewrite -[B]mulr1 ler_pM ?normr_ge0 ?hBound//.
  exact:(real_seminorm_nonnegative hAN.1).
exact:map_slice_volume_form_comass.
Qed.

Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation contraction T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU f hLocal T hT phi).
Local Notation slice T hT y:=(@map_slice R h2 N n k U hU f hLocal T hT y).

(** Source for [federer_4_3_2_1]: "(1) For every psi in D^(m-n)(U),
    integral Phi(y) <T,f,y>(psi) dL^n y = [T restricted f^# (Phi ^
    Omega)](psi)", Federer 4.3.2 (1), p. 438, for every bounded real
    valued Baire function Phi on R^n and T in F_m(U), m = k + n.
    Direct formalisation; the proof is Federer's, p. 438: the left
    side of 4.3.1, p. 435, is an integral against the density xi_psi
    of f#(T restricted psi), and <T,f,y>(psi) = (-1)^(n(m-n))
    <xi_psi(y), Omega> for L^n almost all y by 4.3.1, p. 437. *)
Theorem federer_4_3_2_1 (T:C (k+n)) (hT:flat (k+n) T) (Phi:Y->R)
    (psi:DT k):
  is_slice_bounded_baire_function Phi->
  is_measure_integral Leb (real_total_integrand
    (fun y=>Phi y*value k (slice T hT y) psi))
    (value k (contraction T hT (slice_scalar_volume_form Phi)) psi)%:E.
Proof.
move=>hPhi.
have hForm:=slice_scalar_volume_form_baire hPhi.
have[g hg]:=map_slice_top_density_exists (map_slice_image_flat hLocal hT psi).
have hInt:=map_slice_top_action_integral hForm hg.
have hScaled:=real_total_integral_scale hLeb ((-1)^+(n*k)) hInt.
rewrite (map_slice_form_contraction_value hLocal hT hForm).
rewrite /map_slice_functional.
apply:(slice_real_total_almost_integral hLeb _ hScaled).
have hAE:=measure_almost_everywhere_and hLeb (map_slice_exists_almost hLocal hT)
  (federer_4_3_1_slice_limit_formula hg).
apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y [hS hL] /=.
rewrite (map_slice_radial_limit_unique (hS psi) hL).
rewrite /slice_scalar_volume_form -pairing_rightE linearZ /= pairing_rightE.
by rewrite mulrCA.
Qed.

End SlicePropertiesIntegral.
