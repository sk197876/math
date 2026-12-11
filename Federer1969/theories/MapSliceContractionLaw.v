(** Federer (1969), 4.3.1, p. 437: slicing a contracted flat chain.

    "Clearly, whenever <T,f,y> in D_(m-n)(U), ... <T restricted beta,f,y>
    = (-1)^(nk) <T,f,y> restricted beta for beta in D^k(U) with k <= m -
    n."  We write m - n = a + j, so that beta in D^a(U) and the
    restricted chain T restricted beta has dimension j + n.  The proof
    is the identity (T restricted beta) restricted psi = T restricted
    (beta ^ psi) of 4.1.7, p. 356, which gives f#((T restricted beta)
    restricted psi) = f#(T restricted (beta ^ psi)) and hence the sign
    (-1)^(n a) between the defining functionals of p. 435; one passes
    to the limit rho -> 0+ in the formula of p. 437.  The existence of
    <T restricted beta,f,y> is part of the conclusion. *)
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
  CurrentPointEvaluation MapSliceDensityMeasure NormOpenTopology
  NormClosureBalls NormClassOneUP DirectedSeminormTopology
  SmoothFunctionSupport FunctionalSupportUP CurrentSupportGeometry
  CurrentSupportAgreement CurrentTestOutside CurrentTestFormProduct
  CurrentContraction CurrentBoundarySupport CurrentFlatLipschitzPushforwardUP
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentCompactSmoothApproximation MeasureConullZeroIntegral TensorUP
  Bilinear AlternatingProduct ScalarCoefficients MapSliceSupport
  MapSliceCurrentLaws MapSliceDefinition
  CurrentDegreeTransport FlatCurrentSmoothContraction ComassWedgeSymmetry
  ExteriorHomogeneousProducts AlternatingSum SmoothTestEvaluation
  MapSliceSliceLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [map_slice_form_wedge_assoc]: the alternating product is
    associative, Federer 1.4.2, p. 18, as used in "(T restricted beta)
    restricted psi = T restricted (beta ^ psi)" for 4.3.1, p. 437.
    Supporting lemma: associativity of homogeneous real forms, with the
    identification of the equal degrees a + (b + p) and (a + b) + p. *)
Lemma map_slice_form_wedge_assoc (R:realType) (h2:(1+1:R)!=0)
    (V:lmodType R) a b p (h:(a+(b+p)=a+b+p)%N) (al:A_m V R^o a)
    (be:A_m V R^o b) (ga:A_m V R^o p):
  form_reindex h (form_wedge h2 (@scalar_bilinear R) al
    (form_wedge h2 (@scalar_bilinear R) be ga))=
  form_wedge h2 (@scalar_bilinear R)
    (form_wedge h2 (@scalar_bilinear R) al be) ga.
Proof.
apply:(can_inj (@form_includeK R V R^o (a+b+p))).
rewrite form_reindex_include !form_wedge_include.
exact:(@alternating_wedge_associative R h2 V R^o (fun x y:R^o=>x*y)
  (@scalar_bilinear R) (@mulrA R)).
Qed.

Section MapSliceContractionLaw.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n:nat.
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
Local Notation A:=(A_m Y R^o n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation tval d:=(@current_test_value R h2 N U hU d).
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation contract a p beta T:=
  (@current_contraction R h2 N a p U hU (inc a beta) T).
Local Notation wedgeT a p beta psi:=
  (@current_test_form_product R h2 N a p U hU (inc a beta) psi).
Local Notation Tr d q e:=(@current_degree_transport R h2 N U hU d q e).
Local Notation TrT d q e:=(@current_test_degree_transport R h2 N U hU d q e).
Local Notation TB a j beta T:=(contract a (j+n) beta
  (Tr (a+j+n) (a+(j+n)) (esym (addnA a j n)) T)).
Local Notation Fn k T hT:=
  (@map_slice_functional R h2 N n k U hU f hLocal T hT).
Local Notation slice_at k T hT y Z:=
  (@is_map_slice_at R h2 N n k U hU f hLocal T hT y Z).
Local Notation slice k T hT y:=(@map_slice R h2 N n k U hU f hLocal T hT y).

(** Source for [map_slice_contraction_compose]: "(T restricted beta)
    restricted psi = T restricted (beta ^ psi)", Federer 4.1.7, p. 356,
    used for "<T restricted beta,f,y> = (-1)^(nk) <T,f,y> restricted
    beta", 4.3.1, p. 437.  Supporting lemma for test forms beta in
    D^a(U), psi in D^b(U) and T in D_(a+b+p)(U). *)
Lemma map_slice_contraction_compose a b p (beta:DT a) (psi:DT b)
    (T:C (a+b+p)):
  contract b p psi
    (contract a (b+p) beta (Tr (a+b+p) (a+(b+p)) (esym (addnA a b p)) T))=
  contract (a+b) p (wedgeT a b beta psi) T.
Proof.
apply:(@current_values_extensional R h2 N p U hU)=>chi.
rewrite !current_contraction_evaluation current_degree_transport_evaluation.
suff->:TrT (a+(b+p)) (a+b+p) (esym (esym (addnA a b p)))
    (wedgeT a (b+p) beta (wedgeT b p psi chi))=
  wedgeT (a+b) p (wedgeT a b beta psi) chi by [].
apply:(smooth_test_values_extensional (hE (a+b+p)))=>x hx.
change (tval (a+b+p) (TrT (a+(b+p)) (a+b+p) (esym (esym (addnA a b p)))
    (wedgeT a (b+p) beta (wedgeT b p psi chi))) x=
  tval (a+b+p) (wedgeT (a+b) p (wedgeT a b beta psi) chi) x).
rewrite current_test_degree_transport_values.
rewrite !current_test_form_product_values//.
rewrite -[@current_smooth_value R h2 N U hU (a+b) _ x]
  /(tval (a+b) (wedgeT a b beta psi) x).
rewrite current_test_form_product_values//.
exact:map_slice_form_wedge_assoc.
Qed.

(** Source for [map_slice_contracted_flat]: T restricted beta is a flat
    chain whenever T is, Federer 4.3.1, p. 437, through 4.1.17, p. 374
    (contraction with a smooth form preserves F_(m,K)(U)).  Supporting
    lemma. *)
Lemma map_slice_contracted_flat a j (T:C (a+j+n)) (beta:DT a):
  flat (a+j+n) T->flat (j+n) (TB a j beta T).
Proof.
move=>hT.
have[K hK]:=map_slice_flat_degree_transport (esym (addnA a j n)) hT.
exists K.
exact:(@flat_current_smooth_contraction_supported R h2 N a (j+n) U hU K
  (inc a beta) _ hK).
Qed.

(** Source for [map_slice_image_contraction]: f#((T restricted beta)
    restricted psi) = f#(T restricted (beta ^ psi)), Federer 4.3.1,
    pp. 435 and 437, from 4.1.7, p. 356.  Supporting lemma. *)
Lemma map_slice_image_contraction a j (T:C (a+j+n))
    (hT:flat (a+j+n) T) (beta:DT a) (hB:flat (j+n) (TB a j beta T))
    (psi:DT j):
  @map_slice_image R h2 N n j U hU f hLocal (TB a j beta T) hB psi=
  @map_slice_image R h2 N n (a+j) U hU f hLocal T hT
    (wedgeT a j beta psi).
Proof.
rewrite /map_slice_image.
apply:current_flat_lipschitz_pushforward_congruence.
exact:map_slice_contraction_compose.
Qed.

(** Source for [map_slice_functional_contraction]: [(T restricted beta)
    restricted f^# phi](psi) = (-1)^(n a) [T restricted f^# phi](beta ^
    psi), Federer 4.3.1, pp. 435 and 437, the functional form of
    "<T restricted beta,f,y> = (-1)^(nk) <T,f,y> restricted beta" with
    k = a.  Supporting lemma. *)
Lemma map_slice_functional_contraction a j (T:C (a+j+n))
    (hT:flat (a+j+n) T) (beta:DT a) (hB:flat (j+n) (TB a j beta T))
    (phi:Y->A) (psi:DT j):
  Fn j (TB a j beta T) hB phi psi=
    (-1)^+(n*a)*Fn (a+j) T hT phi (wedgeT a j beta psi).
Proof.
rewrite /map_slice_functional (map_slice_image_contraction hT).
have hSign:(-1)^+(n*a)*(-1)^+(n*(a+j))=(-1)^+(n*j):>R.
  by rewrite mulnDr exprD mulrA -exprMn mulrNN mulr1 expr1n mul1r.
by rewrite -hSign mulrA.
Qed.

(** Source for [federer_4_3_1_slice_contraction]: "Clearly, whenever
    <T,f,y> in D_(m-n)(U), ... <T restricted beta,f,y> = (-1)^(nk)
    <T,f,y> restricted beta for beta in D^k(U) with k <= m - n",
    Federer 4.3.1, p. 437.  Direct formalisation with k = a and m - n =
    a + j: if <T,f,y> = Z exists, then <T restricted beta,f,y> exists
    and equals (-1)^(n a) Z restricted beta. *)
Theorem federer_4_3_1_slice_contraction a j (T:C (a+j+n))
    (hT:flat (a+j+n) T) (beta:DT a) (hB:flat (j+n) (TB a j beta T)) (y:Y)
    (Z:C (a+j)):
  slice_at (a+j) T hT y Z->
  slice_at j (TB a j beta T) hB y ((-1)^+(n*a)*:contract a j beta Z) /\
  slice j (TB a j beta T) hB y=
    (-1)^+(n*a)*:contract a j beta (slice (a+j) T hT y).
Proof.
move=>hZ.
have hS:slice_at j (TB a j beta T) hB y
    ((-1)^+(n*a)*:contract a j beta Z).
  move=>psi e he;have[d [hd hD]]:=hZ (wedgeT a j beta psi) e he.
  exists d;split=>// r hr hrd.
  rewrite (@map_slice_ball_quotient_value R h2 N n j U hU f hLocal).
  rewrite current_value_scale current_contraction_evaluation.
  rewrite (map_slice_functional_contraction hT).
  rewrite mulrCA -mulrBr normrM normrX normrN1 expr1n mul1r.
  rewrite -(@map_slice_ball_quotient_value R h2 N n (a+j) U hU f hLocal).
  exact:hD.
split=>//.
by rewrite (map_slice_at_eq hS) (map_slice_at_eq hZ).
Qed.
End MapSliceContractionLaw.
