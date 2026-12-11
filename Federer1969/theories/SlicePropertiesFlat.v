(** Federer (1969), 4.3.2 (4), pp. 438-439: slices of flat chains.

    "(4) <T,f,y> in F_(m-n,K)(U) for L^n almost all y."  Proof, p. 439:
    "To deduce (4) from (3) we choose currents T_j in N_(m,K)(U) so
    that F_K(T - T_j) -> 0 as j -> infinity, then use 2.4.6 and 4.3.1
    to infer integral^* liminf_(j -> infinity) F_K(<T,f,y> - <T_j,f,y>)
    dL^n y <= liminf_(j -> infinity) integral^* F_K <T - T_j,f,y> dL^n y
    <= lim inf_(j -> infinity) Lip(f|K)^n F_K(T - T_j) = 0."
    The formal proof replaces the integral comparison (2.4.6) by the
    pointwise bound F_K <T - T_j,f,y> <= Lip(f|K)^n D(mu_j,L^n,y) of
    4.3.1, p. 437, with mu_j(R^n) = F_K(T - T_j) < 1/(j+1), and by the
    level estimate c L^n(A) <= mu_j(A) on {D(mu_j,L^n,.) >= c} (2.9.7):
    for L^n almost all y, inf_j D(mu_j,L^n,y) = 0. *)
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
  MapSliceExistence MapSliceLocalFlat CurrentMassFiniteAlgebra
  CurrentSupportGeometry NormalCurrentsUP NormalCurrentLinear
  MapSliceContinuity MapSliceSliceLaws DerivateClosedLevelBounds
  AbsoluteContinuousPart MeasureDerivates SlicePropertiesMass
  SlicePropertiesNormal.
From mathcomp Require Import lra cardinality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_radial_limit_linear]: limits as rho -> 0+ are
    linear, used for <c T + S,f,y> = c <T,f,y> + <S,f,y> in Federer
    4.3.2, p. 439.  Supporting lemma. *)
Lemma slice_radial_limit_linear (R:realType) (g h:R->R) (l l' c:R):
  map_slice_radial_limit g l->map_slice_radial_limit h l'->
  map_slice_radial_limit (fun r=>c*g r+h r) (c * l+l').
Proof.
move=>/(slice_radial_limit_scale c) hg hh e he.
have he2:0<e/2 by rewrite divr_gt0.
have[d1 [hd1 hD1]]:=hg _ he2;have[d2 [hd2 hD2]]:=hh _ he2.
exists (Order.min d1 d2);split;first by rewrite lt_min hd1.
move=>r hr;rewrite lt_min=>/andP[hr1 hr2].
have:=hD1 r hr hr1;have:=hD2 r hr hr2.
move:(c*g r) (c * l) (h r)=>a b u.
rewrite !ltr_norml=>/andP[h1 h1'] /andP[h3 h3'].
apply/andP;split;lra.
Qed.

(** Source for [slice_null_from_bounds]: if c L^n(A) <= 1/(j+1) for
    every j, then L^n(A) = 0; the final step "= 0" of Federer 4.3.2,
    p. 439.  Supporting lemma. *)
Lemma slice_null_from_bounds (R:realType) (m:(\bar R)) (q:R):
  0<q->(0<=m)%E->(forall j:nat,(q%:E * m<=((j.+1)%:R^-1)%:E)%E)->m=0%E.
Proof.
move=>hq;case:m=>[a| |] hm hB.
- have ha0:0<=a:=hm.
  apply/eqP;rewrite eqe eq_le ha0 andbT.
  rewrite leNgt;apply/negP=>ha.
  have[j hj]:=ltr_add_invr (mulr_gt0 hq ha).
  rewrite add0r in hj.
  have:=hB j;rewrite -EFinM lee_fin.
  by rewrite leNgt hj.
- by have:=hB 0%N;rewrite muleC gt0_mulye ?lte_fin.
- by move:hm;rewrite leNgt ltNy0.
Qed.

Section SlicePropertiesFlat.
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
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation flat d T:=(@is_flat_current R h2 N d U hU T).
Local Notation Fn k T hT:=
  (@map_slice_functional R h2 N n k U hU f hLocal T hT).
Local Notation slice_at k T hT y Z:=
  (@is_map_slice_at R h2 N n k U hU f hLocal T hT y Z).
Local Notation slice k T hT y:=(@map_slice R h2 N n k U hU f hLocal T hT y).
Local Notation phi y r:=(@map_slice_ball_form R h2 n y r).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation Vr:=(@centered_closed_ball_relation R [the metricType R of YT]).

(** Source for [slice_value_linear]: (c T + S)(psi) = c T(psi) +
    S(psi), 4.1.1, p. 345, used in Federer 4.3.2, p. 439.
    Supporting lemma. *)
Lemma slice_value_linear d c (T S:C d) (psi:DT d):
  value d (c*:T+S) psi=c*value d T psi+value d S psi.
Proof. by rewrite -!current_point_evaluation_values linearP. Qed.

(** Source for [slice_at_linear]: <c T + S,f,y> = c <T,f,y> + <S,f,y>
    whenever the right side exists, from the definition of 4.3.1,
    p. 437; used in Federer 4.3.2, p. 439, for <T,f,y> - <T_j,f,y> =
    <T - T_j,f,y>.  Supporting lemma. *)
Lemma slice_at_linear k c (T S P:C (k+n)) (hT:flat (k+n) T)
    (hS:flat (k+n) S) (hP:flat (k+n) P) (y:Y) (Z W:C k):
  P=c*:T+S->slice_at k T hT y Z->slice_at k S hS y W->
  slice_at k P hP y (c*:Z+W).
Proof.
move=>hPe hZ hW psi.
have hTS:flat (k+n) (c*:T+S) by rewrite -hPe.
have hE:(fun r=>value k (@map_slice_ball_quotient R h2 N n k U hU f hLocal
    P hP y r) psi)=(fun r=>c*value k (@map_slice_ball_quotient R h2 N n k U
    hU f hLocal T hT y r) psi+value k (@map_slice_ball_quotient R h2 N n k
    U hU f hLocal S hS y r) psi).
  apply:funext=>r;rewrite !map_slice_ball_quotient_value.
  rewrite (@map_slice_functional_current_independent R h2 N n k U hU f hLocal
    P (c*:T+S) hP hTS (phi y r) psi hPe).
  rewrite (@map_slice_functional_linear_current R h2 N n k U hU f hLocal c
    T S hT hS hTS (phi y r) psi (map_slice_ball_form_baire h2 y r)).
  by rewrite mulrDr mulrCA.
rewrite hE slice_value_linear.
exact:(slice_radial_limit_linear c (hZ psi) (hW psi)).
Qed.

Variable K:smooth_compact_set hNX U.
Variable L:R.
Hypothesis hLeast:@is_least_metric_lipschitz_constant R XT YT
  (smooth_compact_carrier K) f L.
Local Notation FlatK d:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation NormalK d:=(@normal_currents_supported_in R h2 N U hU d K).
Local Notation FK d T:=(@current_flat_norm R h2 N d U hU K T).

(** Source for [slice_normal_linear]: N_(m,K)(U) is a vector space,
    Federer 4.1.7, p. 358, used in 4.3.2, p. 439.  Supporting
    lemma. *)
Lemma slice_normal_linear d c (T S:C d):
  NormalK d T->NormalK d S->NormalK d (c*:T+S).
Proof.
move=>[[hT _] hTK] [[hS _] hSK].
have hK:=@current_support_linear_subset R h2 N d U hU K c T S hTK hSK.
split=>//;split;first exact:(locally_normal_current_linear c hT hS).
exact:(@current_support_compact_bound R h2 N d U hU K _ hK).
Qed.

(** Source for [slice_flat_subtract]: T - T_j in F_(m,K)(U) for T in
    F_(m,K)(U) and T_j in N_(m,K)(U), Federer 4.1.12, p. 368, used in
    4.3.2, p. 439.  Supporting lemma. *)
Lemma slice_flat_subtract d (T S:C d):FlatK d T->NormalK d S->FlatK d (T-S).
Proof.
move=>hT hS e he;have[S' [hS' hF]]:=hT e he.
exists (S'-S);split.
  have->:S'-S=(-1)*:S+S' by rewrite scaleN1r addrC.
  exact:slice_normal_linear.
by rewrite opprB addrA subrK.
Qed.

(** Source for [federer_4_3_2_4]: "(4) <T,f,y> in F_(m-n,K)(U) for L^n
    almost all y", Federer 4.3.2 (4), p. 438, for T in F_(m,K)(U), m =
    k + n.  Direct formalisation; the conclusion also records that
    <T,f,y> exists.  Proof of p. 439 with the divergence described in
    the file header: T_j in N_(m,K)(U), F_K(T - T_j) < 1/(j+1), (3) for
    T_j, F_K <T - T_j,f,y> <= Lip(f|K)^n D(mu_j,L^n,y) (4.3.1) and
    L^n {y : D(mu_j,L^n,y) >= c for all j} = 0. *)
Theorem federer_4_3_2_4 k (T:C (k+n)) (hTK:FlatK (k+n) T)
    (hT:flat (k+n) T):
  measure_almost_everywhere Leb [set y|slice_at k T hT y (slice k T hT y) /\
    FlatK k (slice k T hT y)].
Proof.
have hS:forall j:nat,exists S:C (k+n),NormalK (k+n) S /\
    (FK (k+n) (T-S)<((j.+1)%:R^-1)%:E)%E.
  by move=>j;apply:hTK;rewrite invr_gt0 ltr0n.
pose S:=fun j=>projT1 (cid (hS j)).
have hSN:forall j,NormalK (k+n) (S j) by move=>j;exact:(projT2 (cid (hS j))).1.
have hSF:forall j,(FK (k+n) (T-S j)<((j.+1)%:R^-1)%:E)%E.
  by move=>j;exact:(projT2 (cid (hS j))).2.
have hDK:forall j,FlatK (k+n) (T-S j).
  by move=>j;exact:(slice_flat_subtract hTK (hSN j)).
have hD:forall j,flat (k+n) (T-S j) by move=>j;exists K;exact:hDK.
have hSf:forall j,flat (k+n) (S j).
  by move=>j;exists K;exact:(map_slice_normal_flat (hSN j)).
have hEx:=fun j=>@federer_4_3_1_slice_existence R h2 N n k U hU f hLocal K L
  hLeast _ (hDK j) (hD j).
pose mu:=fun j=>projT1 (cid (hEx j)).
have hMu:forall j,is_derivation_measure (mu j).
  by move=>j;exact:(projT2 (cid (hEx j))).1.
have hTot:forall j,mu j setT=FK (k+n) (T-S j).
  by move=>j;exact:(projT2 (cid (hEx j))).2.1.
have hAEj:=fun j=>(projT2 (cid (hEx j))).2.2.2.2.
have hCtx:=current_lipschitz_lebesgue_action_derivation_context R n.
have hLm:=derivation_measure_law (derivation_context_measure hCtx).
pose A:=fun i:nat=>[set y:YT|forall j,exists t:R,
  partial_function_graph (measure_derivate (mu j) Leb Vr) y t%:E /\
  (i.+1)%:R^-1<=t].
have hA:forall i,Leb (A i)=0%E.
  move=>i;have hq:0<(i.+1)%:R^-1:>R by rewrite invr_gt0 ltr0n.
  apply:(slice_null_from_bounds hq (measure_nonnegative hLm _))=>j.
  have hP:forall y,A i y->exists t,partial_function_graph
      (measure_derivate (mu j) Leb Vr) y t /\ (((i.+1)%:R^-1)%:E<=t)%E.
    move=>y hy;have[t [ht htq]]:=hy j.
    by exists t%:E;split=>//;rewrite lee_fin.
  apply:(le_trans (@derivate_closed_upper_level_bound R
    [the metricType R of YT] Leb (mu j) Vr (A i) _ hCtx (hMu j) hq hP)).
  have hmj:=derivation_measure_law (hMu j).
  apply:(le_trans (measure_continuous_part_le hLm
    (derivation_measure_borel_regular (hMu j)) (A i))).
  apply:(le_trans (measure_mono hmj (@subsetT _ (A i)))).
  by rewrite hTot;apply:ltW.
have hAE1:measure_almost_everywhere Leb (\bigcap_(i in [set: nat]) ~` A i).
  apply:(measure_almost_everywhere_countable hLeb);first exact:countableP.
  by move=>i _;rewrite /measure_almost_everywhere setCK.
have hAE2:measure_almost_everywhere Leb (\bigcap_(j in [set: nat])
    ([set y|slice_at k (S j) (hSf j) y (slice k (S j) (hSf j) y) /\
      NormalK k (slice k (S j) (hSf j) y)] `&` [set y|exists t:R,0<=t /\
      partial_function_graph (measure_derivate (mu j) Leb Vr) y t%:E /\
      map_slice_radial_limit (fun r=>fine (mu j
        (@metric_closed_ball R [the metricType R of YT] y r))/
        (euclidean_unit_ball_volume R n*r^+n)) t /\
      slice_at k (T-S j) (hD j) y (slice k (T-S j) (hD j) y) /\
      @current_support R h2 N U hU k (slice k (T-S j) (hD j) y) `<=`
        smooth_compact_carrier K /\
      (FK k (slice k (T-S j) (hD j) y)<=(L^+n*t)%:E)%E])).
  apply:(measure_almost_everywhere_countable hLeb);first exact:countableP.
  move=>j _;apply:(measure_almost_everywhere_and hLeb _ (hAEj j)).
  exact:(federer_4_3_2_3 hLocal hLeast (hSf j) (hSN j)).
have hAE:=measure_almost_everywhere_and hLeb (map_slice_exists_almost hLocal hT)
  (measure_almost_everywhere_and hLeb hAE1 hAE2).
apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y [hZ [hNA hJ]].
split=>// e he.
have hL0:0<=L^+n:=exprn_ge0 _ (least_metric_lipschitz_bound hLeast).1.
have hL1:0<L^+n+1 by rewrite ltr_pwDr.
have[i hi]:=ltr_add_invr (divr_gt0 he hL1).
rewrite add0r in hi.
have hNi:~ A i y by exact:(hNA i I).
have[j hj]:exists j,~ exists t:R,partial_function_graph
    (measure_derivate (mu j) Leb Vr) y t%:E /\ (i.+1)%:R^-1<=t.
  by apply/existsNP=>hall;apply:hNi.
have[[hWj hNj] [t [ht [hG [_ [hDj [_ hFKj]]]]]]]:=hJ j I.
have htq:t<(i.+1)%:R^-1.
  by rewrite ltNge;apply/negP=>htq;apply:hj;exists t.
exists (slice k (S j) (hSf j) y);split=>//.
have hPe:T-S j=(-1)*:S j+T by rewrite scaleN1r addrC.
have hLin:=slice_at_linear (hD j) hPe hWj hZ.
have hEq:=map_slice_at_unique hDj hLin.
rewrite [_-_]addrC -scaleN1r -hEq.
apply:(le_lt_trans hFKj);rewrite lte_fin.
apply:(le_lt_trans (ler_wpM2l hL0 (ltW htq))).
have hq:0<(i.+1)%:R^-1:>R by rewrite invr_gt0 ltr0n.
move:hi;rewrite ltr_pdivlMr// =>hi.
apply:(le_lt_trans _ hi).
by rewrite mulrC ler_pM2l// lerDl ler01.
Qed.

End SlicePropertiesFlat.
