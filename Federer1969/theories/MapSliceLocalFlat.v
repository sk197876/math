(** Federer (1969), 4.3.1, p. 437: slices of locally flat chains.

    "The last equation allows us to define <R,f,y> in D_(m-n)(U)
    whenever R in F_m^loc(U), for L^n almost all y, by requiring that
    <R,f,y> restricted beta = <R restricted beta,f,y> for all beta in
    D^0(U)."  Here m = k + n.  Uniqueness: every psi in D^k(U) equals
    gamma ^ psi for a cutoff gamma in D^0(U) which is 1 near spt psi
    (4.1.7), so Z(psi) = (Z restricted gamma)(psi) is determined.
    Existence: choose a compact exhaustion K_i of U (4.1.1) and
    cutoffs gamma_i equal to 1 near K_i; for L^n almost all y every
    slice <R restricted gamma_i,f,y> exists (countably many null sets);
    by (3c) with k = 0 these slices agree on tests supported where
    gamma_i = gamma_i' = 1, and the local test action theorem of 4.1.14
    assembles them into one current.  For a flat chain R the new slice
    coincides with the slice of p. 437 wherever the latter exists. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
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
  MapSliceSliceLaws MapSliceExistence MapSliceContractionLaw
  CurrentScalarCutoffs SmoothCompactExhaustionUP
  SmoothCompactExhaustionExistence CurrentLocalTestAction
  CurrentTestFormProductLeftSupport ZeroFormScalarProduct
  LipschitzConstantSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceLocalFlat.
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
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation tval d:=(@current_test_value R h2 N U hU d).
Local Notation tsupport d:=(@current_test_support R h2 N d U hU).
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation lflat d T:=(@is_locally_flat_current R h2 N d U hU T).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation contract0 d beta T:=
  (@current_contraction R h2 N 0 d U hU (inc 0 beta) T).
Local Notation wedge0 d gamma psi:=
  (@current_test_form_product R h2 N 0 d U hU (inc 0 gamma) psi).
Local Notation Tr d q e:=(@current_degree_transport R h2 N U hU d q e).
Local Notation one0:=(@zero_form R X R^o 1).
Local Notation slice_at k T hT y Z:=
  (@is_map_slice_at R h2 N n k U hU f hLocal T hT y Z).
Local Notation slice k T hT y:=(@map_slice R h2 N n k U hU f hLocal T hT y).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).

(** Source for [map_slice_test_value_outside]: a test form vanishes off
    its support, Federer 4.1.1, p. 344, as used for the cutoffs of
    4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_test_value_outside d (chi:DT d) x:
  U x->~tsupport d chi x->tval d chi x=0.
Proof.
move=>hx hNot;apply:contrapT=>hNonzero;apply:hNot;split=>//.
exact:(@subset_closure XT _ x hNonzero).
Qed.

(** Source for [map_slice_scalar_product_values]: (gamma ^ psi)(x) =
    gamma(x) psi(x) for a scalar test gamma in D^0(U), Federer 4.1.6
    and 4.1.7, pp. 352-356, as used for beta in D^0(U) in 4.3.1,
    p. 437.  Supporting lemma. *)
Lemma map_slice_scalar_product_values d (gamma:DT 0) (psi:DT d) x:U x->
  tval d (wedge0 d gamma psi) x=zero_form_value (tval 0 gamma x)*:tval d psi x.
Proof.
move=>hx.
change (tval (0+d) (wedge0 d gamma psi) x=
  zero_form_value (tval 0 gamma x)*:tval d psi x).
rewrite current_test_form_product_values//.
rewrite -[@current_smooth_value R h2 N U hU 0 _ x]zero_form_valueK.
exact:original_zero_form_wedge_scalar.
Qed.

(** Source for [map_slice_cutoff_test_fix]: gamma ^ psi = psi when the
    scalar test gamma equals 1 on a set containing spt psi, Federer
    4.1.7, p. 358, as used for the cutoffs of 4.3.1, p. 437.
    Supporting lemma. *)
Lemma map_slice_cutoff_test_fix d (gamma:DT 0) (V:set X) (psi:DT d):
  (forall x,V x->tval 0 gamma x=one0)->tsupport d psi `<=` V->
  wedge0 d gamma psi=psi.
Proof.
move=>hOne hSub.
apply:(smooth_test_values_extensional (hE d))=>x hx.
change (tval d (wedge0 d gamma psi) x=tval d psi x).
rewrite map_slice_scalar_product_values//.
case:(pselect (V x))=>hV.
- by rewrite hOne// zero_formK scale1r.
- have h0:=map_slice_test_value_outside hx (fun h=>hV (hSub x h)).
  by rewrite h0 scaler0.
Qed.

(** Source for [map_slice_scalar_contraction_commute]: (T restricted
    delta) restricted gamma = (T restricted gamma) restricted delta for
    scalar tests gamma, delta in D^0(U), Federer 4.1.7, p. 356, as used
    in 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_scalar_contraction_commute d (gamma delta:DT 0) (T:C d):
  contract0 d gamma (contract0 d delta T)=
    contract0 d delta (contract0 d gamma T).
Proof.
apply:(@current_values_extensional R h2 N d U hU)=>chi.
rewrite !current_contraction_evaluation.
suff hEq:wedge0 d delta (wedge0 d gamma chi)=
    wedge0 d gamma (wedge0 d delta chi) by rewrite hEq.
apply:(smooth_test_values_extensional (hE d))=>x hx.
change (tval d (wedge0 d delta (wedge0 d gamma chi)) x=
  tval d (wedge0 d gamma (wedge0 d delta chi)) x).
rewrite !map_slice_scalar_product_values//.
by rewrite !scalerA mulrC.
Qed.

(** Source for [map_slice_cutoff_contraction]: (T restricted gamma)
    restricted beta = T restricted beta when gamma in D^0(U) equals 1
    on a set containing spt beta, Federer 4.1.7, pp. 356-358, as used
    in 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_cutoff_contraction d (gamma beta:DT 0) (V:set X) (T:C d):
  (forall x,V x->tval 0 gamma x=one0)->tsupport 0 beta `<=` V->
  contract0 d beta (contract0 d gamma T)=contract0 d beta T.
Proof.
move=>hOne hSub.
apply:(@current_values_extensional R h2 N d U hU)=>chi.
rewrite !current_contraction_evaluation.
have hS:tsupport d (wedge0 d beta chi) `<=` V.
  exact:(subset_trans
    (@current_test_form_product_left_support R h2 N 0 d U hU beta chi) hSub).
by rewrite (map_slice_cutoff_test_fix hOne hS).
Qed.

(** Source for [map_slice_flat_locally_flat]: F_m(U) is contained in
    F_m^loc(U), Federer 4.1.12, p. 368, through 4.1.17, p. 374, as
    used for "R in F_m^loc(U)" in 4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_flat_locally_flat d (T:C d):flat d T->lflat d T.
Proof.
move=>[K hK] gamma;exists K.
exact:(@flat_current_smooth_contraction_supported R h2 N 0 d U hU K
  (inc 0 gamma) T hK).
Qed.

(** Source for [map_slice_scalar_slice_contraction]: "<T restricted
    beta,f,y> = (-1)^(nk) <T,f,y> restricted beta" with k = 0, Federer
    4.3.1, p. 437, the case used in the definition of <R,f,y> for R in
    F_m^loc(U).  Supporting lemma: the case a = 0 of
    [federer_4_3_1_slice_contraction] without degree transports. *)
Lemma map_slice_scalar_slice_contraction (T:C (k+n)) (hT:flat (k+n) T)
    (beta:DT 0) (hB:flat (k+n) (contract0 (k+n) beta T)) (y:Y) (Z:C k):
  slice_at k T hT y Z->slice_at k (contract0 (k+n) beta T) hB y
    (contract0 k beta Z).
Proof.
move=>hZ.
have hId:Tr (0+k+n) (0+(k+n)) (esym (addnA 0 k n)) T=T:=
  @map_slice_degree_transport_id R h2 N U hU (k+n) (esym (addnA 0 k n)) T.
have hB':flat (k+n)
    (contract0 (k+n) beta (Tr (0+k+n) (0+(k+n)) (esym (addnA 0 k n)) T)).
  by rewrite hId.
have[h _]:=@federer_4_3_1_slice_contraction R h2 N n U hU f hLocal 0 k T hT
  beta hB' y Z hZ.
move:hB' h;rewrite hId muln0 expr0 scale1r=>hB' h.
exact:(map_slice_at_proof_independent hB h).
Qed.

(** Source for [is_map_slice_local_at]: "<R,f,y> restricted beta =
    <R restricted beta,f,y> for all beta in D^0(U)", Federer 4.3.1,
    p. 437.  Definition: Z is the slice of the locally flat chain R at
    y; the slices <R restricted beta,f,y> exist and equal Z restricted
    beta. *)
Definition is_map_slice_local_at (T:C (k+n)) (hT:lflat (k+n) T) (y:Y)
    (Z:C k):Prop:=
  forall beta:DT 0,slice_at k (contract0 (k+n) beta T) (hT beta) y
    (contract0 k beta Z).

(** Source for [map_slice_local]: "The last equation allows us to
    define <R,f,y> in D_(m-n)(U) whenever R in F_m^loc(U)", Federer
    4.3.1, p. 437.  Definition: the current of [is_map_slice_local_at]
    whenever it exists, and 0 otherwise. *)
Definition map_slice_local (T:C (k+n)) (hT:lflat (k+n) T) (y:Y):C k:=
  xget 0 [set Z|is_map_slice_local_at hT y Z].

(** Source for [map_slice_local_at_unique]: the requirement
    "<R,f,y> restricted beta = <R restricted beta,f,y> for all beta in
    D^0(U)" determines <R,f,y>, Federer 4.3.1, p. 437.  Supporting
    lemma: uniqueness. *)
Lemma map_slice_local_at_unique (T:C (k+n)) (hT:lflat (k+n) T) (y:Y)
    (Z Z':C k):
  is_map_slice_local_at hT y Z->is_map_slice_local_at hT y Z'->Z=Z'.
Proof.
move=>hZ hZ'.
apply:(@current_values_extensional R h2 N k U hU)=>psi.
have[K hK]:=smooth_test_support_bound (hE k) psi.
have[gamma [W [_ [hKW [_ hOne]]]]]:=
  @current_compact_scalar_cutoff R h2 N U hU K.
have hSub:tsupport k psi `<=` W:=subset_trans hK hKW.
have hFix:=map_slice_cutoff_test_fix hOne hSub.
have hEq:=map_slice_at_unique (hZ gamma) (hZ' gamma).
have->:value k Z psi=value k (contract0 k gamma Z) psi.
  by rewrite current_contraction_evaluation hFix.
by rewrite hEq current_contraction_evaluation hFix.
Qed.

(** Source for [map_slice_exists_almost]: "for L^n almost all y in R^n
    there exists a current <T,f,y> in D_(m-n)(U)", Federer 4.3.1,
    p. 437, for T in F_m(U).  Supporting lemma: a consequence of
    [federer_4_3_1_slice_existence] with K and Lip(f|K) chosen for T. *)
Lemma map_slice_exists_almost (T:C (k+n)) (hT:flat (k+n) T):
  measure_almost_everywhere Leb [set y|slice_at k T hT y (slice k T hT y)].
Proof.
have[K hK]:=hT.
have hLip:=@norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U f
  (smooth_compact_carrier K) hU hLocal (smooth_compact_is_compact K)
  (smooth_compact_in_domain K).
have hLeast:=LipschitzConstant.laws hLip.
have[mu [_ [_ [_ [_ hAE]]]]]:=@federer_4_3_1_slice_existence R h2 N n k U hU
  f hLocal K _ hLeast T hK hT.
apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y [t [_ [_ [_ [h _]]]]].
exact:h.
Qed.

(** Source for [map_slice_local_exists_at]: "The last equation allows
    us to define <R,f,y> ... by requiring that <R,f,y> restricted beta
    = <R restricted beta,f,y> for all beta in D^0(U)", Federer 4.3.1,
    p. 437.  Supporting lemma (one point y): if the slices <R
    restricted gamma_i,f,y> exist for cutoffs gamma_i equal to 1 on W_i
    containing K_i, where K_i is a compact exhaustion of U, then
    <R,f,y> exists; the local action of 4.1.14, p. 371, glues the
    slices <R restricted gamma_i,f,y>. *)
Lemma map_slice_local_exists_at (T:C (k+n)) (hT:lflat (k+n) T)
    (Kx:nat->smooth_compact_set hNX U) (hKx:is_smooth_compact_exhaustion Kx)
    (gamma:nat->DT 0) (W:nat->set X) (y:Y):
  (forall i,smooth_compact_carrier (Kx i) `<=` W i)->
  (forall i x,W i x->tval 0 (gamma i) x=one0)->
  (forall i,slice_at k (contract0 (k+n) (gamma i) T) (hT (gamma i)) y
    (slice k (contract0 (k+n) (gamma i) T) (hT (gamma i)) y))->
  exists Q:C k,is_map_slice_local_at hT y Q.
Proof.
move=>hKW hOne hZ.
pose Zi i:=slice k (contract0 (k+n) (gamma i) T) (hT (gamma i)) y.
have hCover:forall d (chi:DT d),exists i,tsupport d chi `<=` W i.
  move=>d chi;have[K hK]:=smooth_test_support_bound (hE d) chi.
  have[i [V [_ [hKV hVK]]]]:=smooth_compact_exhaustion_neighbourhood hKx K.
  by exists i=>x hx;apply:hKW;apply:hVK;apply:hKV;apply:hK.
have hF:forall i0,lflat (k+n) (contract0 (k+n) (gamma i0) T):=
  fun i0=>map_slice_flat_locally_flat (hT (gamma i0)).
have hAgree:forall i i' (psi:DT k),tsupport k psi `<=` W i->
    tsupport k psi `<=` W i'->value k (Zi i) psi=value k (Zi i') psi.
  move=>i i' psi hi hi'.
  have hS1:=map_slice_scalar_slice_contraction (hF i (gamma i')) (hZ i).
  have hS2:=map_slice_scalar_slice_contraction (hF i' (gamma i)) (hZ i').
  have hEq:contract0 k (gamma i') (Zi i)=contract0 k (gamma i) (Zi i').
    move:(hF i (gamma i')) hS1.
    rewrite (map_slice_scalar_contraction_commute (gamma i') (gamma i) T).
    move=>hB1 hS1.
    exact:(map_slice_at_unique hS1 (map_slice_at_proof_independent hB1 hS2)).
  have->:value k (Zi i) psi=value k (contract0 k (gamma i') (Zi i)) psi.
    by rewrite current_contraction_evaluation
      (map_slice_cutoff_test_fix (hOne i') hi').
  by rewrite hEq current_contraction_evaluation
    (map_slice_cutoff_test_fix (hOne i) hi).
pose iota (psi:DT k):=xget 0%N [set i|tsupport k psi `<=` W i].
have hIota:forall psi:DT k,tsupport k psi `<=` W (iota psi).
  move=>psi;have[i hi]:=hCover k psi.
  exact:(@xgetPex _ 0%N [set i|tsupport k psi `<=` W i] (ex_intro _ i hi)).
pose Lf:=fun psi:DT k=>(value k (Zi (iota psi)) psi:R^o).
have hAction:@is_current_local_test_action R h2 N k U hU Lf.
  move=>K;have[i [V [_ [hKV hVK]]]]:=smooth_compact_exhaustion_neighbourhood
    hKx K.
  exists (Zi i)=>psi hpsi;rewrite /Lf.
  apply:hAgree;first exact:hIota.
  by move=>x hx;apply:hKW;apply:hVK;apply:hKV;apply:hpsi.
have[Q hQ]:=@current_local_test_action_exists R h2 N k U hU Lf hAction.
exists Q=>beta.
have[i hi]:=hCover 0%N beta.
have h:=map_slice_scalar_slice_contraction (hF i beta) (hZ i).
move:(hF i beta) h.
rewrite (map_slice_cutoff_contraction T (hOne i) hi)=>hB h.
have hEq:contract0 k beta Q=contract0 k beta (Zi i).
  apply:(@current_values_extensional R h2 N k U hU)=>chi.
  rewrite !current_contraction_evaluation hQ /Lf.
  apply:hAgree;first exact:hIota.
  exact:(subset_trans
    (@current_test_form_product_left_support R h2 N 0 k U hU beta chi) hi).
rewrite hEq.
exact:(map_slice_at_proof_independent (hT beta) h).
Qed.

(** Source for [federer_4_3_1_slice_locally_flat]: "The last equation
    allows us to define <R,f,y> in D_(m-n)(U) whenever R in
    F_m^loc(U), for L^n almost all y, by requiring that <R,f,y>
    restricted beta = <R restricted beta,f,y> for all beta in D^0(U)",
    Federer 4.3.1, p. 437.  Direct formalisation with m = k + n: for
    L^n almost all y there is exactly one such current, namely
    [map_slice_local]. *)
Theorem federer_4_3_1_slice_locally_flat (T:C (k+n)) (hT:lflat (k+n) T):
  measure_almost_everywhere Leb [set y|
    is_map_slice_local_at hT y (map_slice_local hT y) /\
    forall Z:C k,is_map_slice_local_at hT y Z->Z=map_slice_local hT y].
Proof.
have[Kx hKx]:=@smooth_compact_exhaustion_exists R X NX hNX N
  (@coordinate_basis R N) (@coordinate_basisP R N) U hU.
have hCut:forall i:nat,exists gW:DT 0*set X,
    smooth_compact_carrier (Kx i) `<=` gW.2 /\
    forall x,gW.2 x->tval 0 gW.1 x=one0.
  move=>i;have[gamma [W [_ [hKW [_ hOne]]]]]:=
    @current_compact_scalar_cutoff R h2 N U hU (Kx i).
  by exists (gamma,W).
have[g hg]:=choice hCut.
pose gamma i:=(g i).1.
pose W i:=(g i).2.
have hAE:measure_almost_everywhere Leb (\bigcap_(i in [set: nat])
    [set y|slice_at k (contract0 (k+n) (gamma i) T) (hT (gamma i)) y
      (slice k (contract0 (k+n) (gamma i) T) (hT (gamma i)) y)]).
  apply:(measure_almost_everywhere_countable hLeb (countableP _))=>i _.
  exact:(map_slice_exists_almost (hT (gamma i))).
apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y hy.
have[Q hQ]:=@map_slice_local_exists_at T hT Kx hKx gamma W y
  (fun i=>(hg i).1) (fun i=>(hg i).2) (fun i=>hy i I).
have hDef:is_map_slice_local_at hT y (map_slice_local hT y).
  exact:(xgetPex 0 (ex_intro _ Q hQ)).
split=>// Z hZ.
exact:(map_slice_local_at_unique hZ hDef).
Qed.

(** Source for [federer_4_3_1_slice_locally_flat_agreement]: the slice
    <R,f,y> of R in F_m^loc(U) defined by "<R,f,y> restricted beta =
    <R restricted beta,f,y> for all beta in D^0(U)" agrees with the
    slice <T,f,y> of p. 437 for T in F_m(U) (in particular for T in
    F_(m,K)(U)) whenever the latter exists, Federer 4.3.1, p. 437.
    Direct formalisation of the consistency of the two definitions. *)
Theorem federer_4_3_1_slice_locally_flat_agreement (T:C (k+n))
    (hT:flat (k+n) T) (hL:lflat (k+n) T) (y:Y) (Z:C k):
  slice_at k T hT y Z->is_map_slice_local_at hL y Z /\ map_slice_local hL y=Z.
Proof.
move=>hZ.
have hS:is_map_slice_local_at hL y Z.
  by move=>beta;exact:(map_slice_scalar_slice_contraction (hL beta) hZ).
split=>//.
apply:(map_slice_local_at_unique _ hS).
exact:(xgetPex 0 (ex_intro _ Z hS)).
Qed.
End MapSliceLocalFlat.
