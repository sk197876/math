(** Federer (1969), 4.3.11, pp. 448–449: the weighted
    formula on the original open domain. The compact
    extension and restriction are by 4.1.15, p. 372,
    and the prescribed value uses the limits of 4.3.1,
    p. 437. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormOpenDomainLaws
  NormRegularity NormClassZeroTopology NormClassHigherRestriction NormLocalLipschitzScalarProduct HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric EuclideanSubmanifoldUP TangentConeUP
  EuclideanFullDomainMeasure CompactSupportFunctionUP SmoothCompactSet
  CurrentSpaces CurrentDomain CurrentSupportGeometry CurrentDegreeTransport CurrentDegreeTransportSupport
  CurrentIntegrationCriterion CurrentMassSealed CurrentFiniteMassRepresentation CurrentOrientationSealed
  CurrentOpenAmbientVariationSealed CurrentOpenRestriction CurrentOpenIdentitySmooth
  CurrentMapDifferential CurrentFlatSupportNeighbourhoodRestriction
  CurrentApproximationOpenRestriction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatSmoothPushforward
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentUnionInclusions FlatCurrentsUP FlatCurrentFinite
  SliceTimeDegreeTransport CurrentRectifiableSourceUP LipschitzUP LipschitzBasic
  ClassOneCompactGlobalLipschitzRepresentative MetricDensities PartialFunctionUP
  MapSliceDefinition MapSliceImage MapSliceSliceLaws SlicePropertiesDegreeLocal
  HausdorffMeasure MeasureUP SliceTransverseFull SliceTransverseTopBoundary SliceTransverseOpenSlice
  SliceTransverseInclusion SliceTransverseScalarExtension SliceTransverseOpenOrientation
  SliceTransverseOpenField SliceTransverseWeight SliceTransverseWeightAlgebra SliceTransverseWeightImage.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenTheorem.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation m := (n+k)%N.
Local Notation d := (k+n)%N.
Local Notation E a := (R_n R a).
Local Notation X := (E N).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation NC := (fun t:R^o=>`|t|).
Local Notation Full a := (fun _ : E a=>True).
Local Notation hFull a := (fun (x:E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Variable U : set (XT N).
Hypothesis hU : forall x,U x -> norm_domain_interior (NX N) U x.
Local Notation UT := (current_domain R N U).
Local Notation CF a := (@current_space R h2 N (Full N) (hFull N) a).
Local Notation CU a := (@current_space R h2 N U hU a).
Local Notation FF a := (@is_flat_current R h2 N a (Full N) (hFull N)).
Local Notation FU a := (@is_flat_current R h2 N a U hU).
Local Notation RF a := (@is_integration_representable_current R h2 N a (Full N) (hFull N)).
Local Notation RU a := (@is_integration_representable_current R h2 N a U hU).
Local Notation SF a := (@current_support R h2 N (Full N) (hFull N) a).
Local Notation SU a := (@current_support R h2 N U hU a).
Local Notation NF a := (@is_normal_current R h2 N (Full N) (hFull N) a).
Local Notation RS a := (@current_open_restriction R h2 N a U (Full N) hU (hFull N) (fun _ _=>Logic.I)).
Local Notation TrF := (@current_degree_transport R h2 N (Full N) (hFull N) m d (addnC n k)).
Local Notation TrU := (@current_degree_transport R h2 N U hU m d (addnC n k)).
Local Notation G V hV T hT := (@CurrentOpenAmbientVariation.value R h2 N m V hV T hT).
Local Notation Ori V hV T hT := (@CurrentOrientation.value R h2 N m V hV T hT).
Local Notation H a := (@hausdorff_measure R (IT N) a).
Local Notation sp := (@real_function_support R (XT N)).
Local Notation idLoc := (@slice_transverse_identity_local R N U hU).
Local Notation Inc q := (@CurrentFlatLipschitzPushforward.value R h2 N N q U (Full N)
  hU (hFull N) (fun x:X=>x) (fun _ _=>Logic.I) idLoc).
Local Notation pt x := (@euclidean_full_domain_point R N x).
Local Notation Loc V := (@is_locally_metric_lipschitz R (XT N) (XT n) V).
Local Notation AtU f hf P hP z S := (@is_map_slice_at R h2 N n k U hU f hf P hP z S).
Local Notation AtF f hf P hP z S := (@is_map_slice_at R h2 N n k (Full N) (hFull N) f hf P hP z S).

(** Source for [agree_at_support]: the slice in Federer 4.3.1,
    p. 437, depends on the map on the support of the sliced current.
    This transfers the formula of 4.3.11, p. 449, to the open domain. *)
Local Lemma agree_at_support f g (hf:Loc U f) (hg:Loc U g)
    (P:CU d) (hP:FU d P) z (S:CU k) :
  (forall x,SU d P x -> f x=g x) -> AtU f hf P hP z S -> AtU g hg P hP z S.
Proof.
move=> hA hAt psi.
have eQ : (fun r=>@current_value R h2 N U hU k
    (@map_slice_ball_quotient R h2 N n k U hU f hf P hP z r) psi)=
    (fun r=>@current_value R h2 N U hU k
    (@map_slice_ball_quotient R h2 N n k U hU g hg P hP z r) psi).
  apply: funext=> r; rewrite !map_slice_ball_quotient_value /map_slice_functional.
  by rewrite (@slice_degree_image_agreement R h2 N n k U hU f g hf hg P hP psi hA).
have h := hAt psi.
by rewrite eQ in h.
Qed.

Variable T : CU m.
Hypothesis hTI : @is_integral_current R h2 N U hU m T.
Let hTN := @integral_current_is_normal R h2 N m U hU T hTI.
Local Notation hT := hTN.1.1.
Hypothesis hPositive : (0<m)%N.
Variables (alpha : X->R) (f : X->E n) (D : X->Hom X (E n)).
Hypotheses (hAlpha1 : norm_class_one (NX N) NC U alpha)
  (hf : is_norm_class_one_field (NX N) (NX n) U f D).
Let hAlpha : norm_class_zero (NX N) NC U alpha.
Proof. have [A hA] := hAlpha1; exact: (norm_class_one_zero hA). Qed.
Local Notation hl := (@norm_class_one_locally_metric_lipschitz R X (E n) (NX N) (NX n)
  (hNX N) (hNX n) U f (ex_intro _ D hf)).
Local Notation Wt a ha := (@slice_transverse_weight R h2 N m U hU T hT a ha).
Local Notation GP := (G U hU T hT).
Local Notation Bd := (@slice_transverse_open_boundary_support R h2 N U hU m T).
Local Notation B := (sp alpha `&` Bd).
Variables (A O : set (XT N)) (I : finType) (L : I->set (XT N)).
Hypotheses (hA : @is_euclidean_submanifold R N m 1 A) (hTA : SU m T `<=` A)
  (hRank : forall x,sp alpha x -> SU m T x -> forall y,exists v,
    norm_tangent_cone (NX N) A x v /\ D x v=y)
  (hO : open O) (hBO : B `<=` O)
  (hLi : forall i,@is_euclidean_submanifold R N m.-1 1 (L i))
  (hCover : B `<=` \bigcup_i L i)
  (hClosure : forall i,O `&` @closure (XT N) (L i) `<=` L i)
  (hRankL : forall i x,B x -> L i x -> forall y,exists v,
    norm_tangent_cone (NX N) (L i) x v /\ D x v=y).
Variable c : R.
Hypothesis (hc : 0<c) (hCap : forall x,SU m T x -> (@upper_metric_density R (IT N) m GP x<c%:E)%E).
Variable z : E n.
Local Notation Bz := (B `&` [set x | f x=z]).
Local Notation Field := (@slice_transverse_open_fibre_field R h2 N n k U hU T hT f D z alpha).
Local Notation P0 := (TrU (Wt alpha hAlpha)).

(** Source for [federer_4_3_11_transverse]: the boundary
    fibre is null and the weighted slice has the displayed
    actual coefficient in Federer 4.3.11, p. 449.
    Integer weights on the fibre give the integral class
    in the separate integral-cut theorem. *)
Theorem federer_4_3_11_transverse :
  H k Bz=0%E /\
  exists (hP : FU d P0) (S:CU k),
    FU k S /\ AtU f hl P0 hP z S /\
    @is_current_rectifiable_source R h2 N k U hU Field S.
Proof.
have hSU : SU m T `<=` U by move=> x hx; exact: hx.1.
pose K := @Build_smooth_compact_set R X (NX N) (hNX N) U (SU m T) hSU hTN.2.
have hTK : @is_flat_current_supported_in R h2 N m U hU K T.
  apply: (@supported_normal_current_is_flat R h2 N m U hU K T).
  split; first exact: hTN.
  exact: subset_refl.
pose hTF := (ex_intro _ K hTK : FU m T).
pose Q := Inc m T hTF.
have hQN : NF m Q :=
  @current_flat_lipschitz_pushforward_normal R h2 N N m U (Full N) hU (hFull N)
    (fun x:X=>x) (fun _ _=>Logic.I) idLoc T hTF hTN.
pose hQ := @current_finite_mass_representation R h2 N m (Full N) (hFull N) Q
  (@normal_current_is_flat_finite_mass R h2 N m (Full N) (hFull N) Q hQN).2.
have [eR eS] := @slice_transverse_compact_inclusion_exact R h2 N U hU m T hTF.
have eG := @slice_transverse_compact_inclusion_variation R h2 N U hU m T hTF hT hQ.
have eBd := @slice_transverse_inclusion_boundary_support R h2 N U hU m T hTF.
have hBT : Bd `<=` SU m T.
  exact: (@slice_transverse_open_boundary_support_subset R h2 N U hU m T).
have [F [V [hV [hKV [hVU [_ [hFnorm [eF eFmap]]]]]]]] :=
  @class_one_compact_global_lipschitz_representative R N n U hU K f (ex_intro _ D hf).
have [DF hDF] := hFnorm.
have eD x : V x -> DF x=D x.
  move=> hx.
  have h1 := @current_map_differential_unique R N n (Full N) F x (DF x) (norm_class_one_differential hDF Logic.I).
  have h2D := @current_map_differential_unique R N n U f x (D x)
    (norm_class_one_differential hf (@hVU x hx)).
  exact: (etrans (esym h1) (etrans (@eFmap x hx) h2D)).
have [beta [W [hW [hKW [hWU [hBeta eBeta]]]]]] :=
  @slice_transverse_compact_scalar_extension R N U hU K alpha hAlpha.
pose BF := sp beta `&` @slice_transverse_boundary_support R h2 N m Q.
have eB : BF=B.
  rewrite /BF eBd; apply/seteqP; split=> x [hx hBd];
    have hPoint := @hKW x (@hBT x hBd);
    have h := @slice_transverse_support_agreement R (XT N) beta alpha W hW eBeta x hPoint.
  - exact: (conj (h.1 hx) hBd).
  exact: (conj (h.2 hx) hBd).
have eBz : BF `&` [set x | F x=z]=Bz.
  rewrite eB; apply/seteqP; split=> x [hx hz]; split=> //.
  - change (f x=z).
    exact: (etrans (esym (@eF x (@hKV x (@hBT x hx.2)))) hz).
  change (F x=z).
  exact: (etrans (@eF x (@hKV x (@hBT x hx.2))) hz).
have hRankF x : sp beta x -> SF m Q x -> forall y, exists v,
    norm_tangent_cone (NX N) A x v /\ DF x v=y.
  move=> hb hQ0 y.
  have hx : SU m T x by rewrite -eS.
  have ha := (@slice_transverse_support_agreement R (XT N) beta alpha W hW eBeta x (@hKW x hx)).1 hb.
  rewrite (@eD x (@hKV x hx)); exact: (@hRank x ha hx y).
have hRankLF i x : BF x -> L i x -> forall y,exists v,
    norm_tangent_cone (NX N) (L i) x v /\ DF x v=y.
  move=> hx hL y; rewrite eB in hx.
  rewrite (@eD x (@hKV x (@hBT x hx.2))); exact: (@hRankL i x hx hL y).
have hCapF x : SF m Q x -> (@upper_metric_density R (IT N) m (G (Full N) (hFull N) Q hQ) x<c%:E)%E.
  rewrite eS eG=> hx; exact: (@hCap x hx).
have hTQA : SF m Q `<=` A by rewrite eS.
have hBOF : BF `<=` O by rewrite eB.
have hCoverF : BF `<=` \bigcup_i L i by rewrite eB.
have [hNull [hPF [S [hSF [hAt hSource]]]]] :=
  @federer_4_3_11_transverse_full R h2 N n k Q hQ hQN hPositive beta F DF hBeta hDF A O I L hA
    hTQA hRankF hO hBOF (@hLi) hCoverF (@hClosure) hRankLF c hc hCapF z.
split; first by rewrite eBz in hNull.
have hBetaU := @norm_class_zero_open_restriction R X R^o (NX N) NC (Full N) U beta (subsetT _) hU hBeta.
pose Qw := @slice_transverse_weight R h2 N m (Full N) (hFull N) Q hQ beta hBeta.
pose Pb := Wt beta hBetaU.
pose Pa := Wt alpha hAlpha.
pose hPb := (ex_intro _ K (@slice_transverse_weight_flat R h2 N m U hU T hT
  beta hBetaU K hTK) : FU m Pb).
have hPaK := @slice_transverse_weight_flat R h2 N m U hU T hT alpha hAlpha K hTK.
pose hPa := (ex_intro _ K hPaK : FU m Pa).
have ePb : Pb=Pa.
  apply: (@slice_transverse_weight_agrees_on_support R h2 N m U hU T hT beta alpha hBetaU hAlpha).
  by move=> x hx; exact: (@eBeta x (@hKW x hx)).
have hClassId := (@norm_class_firstP R X X (NX N) (NX N) (hNX N) (hNX N) U (fun x:X=>x)).1
  (@current_open_identity_smooth R N U hU 1%N).
have eW := @slice_transverse_weight_image R h2 N N m U (Full N) hU (hFull N)
  (fun x:X=>x) (fun _ _=>Logic.I) idLoc hClassId
  K T hT hTK beta hBeta hBetaU hQ.
have eQw : RS m Qw=Pa.
  change (Inc m Pb hPb=Qw) in eW.
  rewrite -eW.
  exact: (etrans (@slice_transverse_compact_inclusion_exact R h2 N U hU m Pb hPb).1 ePb).
pose Qp := TrF Qw.
have eRp : RS d Qp = P0.
  by rewrite /Qp (@slice_transverse_open_degree_restriction R h2 N U hU m d (addnC n k) Qw) eQw.
have hQwS : SF d Qp `<=` U.
  rewrite /Qp current_degree_transport_support.
  move=> x hx.
  have hOrig : SF m Q x :=
    @slice_transverse_weight_support R h2 N m (Full N) (hFull N) Q hQ beta hBeta x hx.
  have hOrigU : SU m T x by rewrite -eS.
  exact: (@hSU x hOrigU).
pose hPU := (ex_intro _ K (@slice_time_flat_transport_supported R h2 N U hU m d (addnC n k)
  K Pa hPaK) : FU d P0).
pose hP0 := (eq_ind_r (FU d) hPU eRp : FU d (RS d Qp)).
pose hFL := @norm_class_one_locally_metric_lipschitz R X (E n) (NX N) (NX n) (hNX N) (hNX n)
  (Full N) F (ex_intro _ DF hDF).
have hAt0 := @slice_transverse_open_slice R h2 N n k (Full N) U (hFull N) hU (fun _ _=>Logic.I)
  F hFL Qp hPF hP0 hQwS z S hAt.
pose hFUL := (@metric_local_lipschitz_domain_restriction R (XT N) (XT n) (Full N) U F (fun _ _=>Logic.I) hFL).
have hSU0 : SF k S `<=` U.
  move=> x hx.
  have hSpt := (@federer_4_3_1_slice_support R h2 N n (Full N) (hFull N) F hFL k Qp hPF z S hAt x hx).2.
  exact: (@hQwS x hSpt).
have [hSflat _] := @flat_current_support_neighbourhood_restriction R h2 N k (Full N) U
  (hFull N) hU (fun _ _=>Logic.I) S hSF hSU0.
have hH (P : CU d) (hp : FU d P) : P = P0 -> AtU F hFUL P hp z (RS k S) ->
    AtU F hFUL P0 hPU z (RS k S).
  move=> e; subst P.
  by rewrite (Prop_irrelevance hp hPU).
have hAtF := @hH (RS d Qp) hP0 eRp hAt0.
have hAgree x : SU d P0 x -> F x = f x.
  rewrite current_degree_transport_support=> hx.
  have hOrig := @slice_transverse_weight_support R h2 N m U hU T hT alpha hAlpha x hx.
  exact: (@eF x (@hKV x hOrig)).
have hAtP := @agree_at_support F f hFUL hl P0 hPU z (RS k S) hAgree hAtF.
have eOri b v : partial_function_graph (Ori (Full N) (hFull N) Q hQ) (pt (set_val b)) v <->
    partial_function_graph (Ori U hU T hT) b v.
  pose hO0 := (eq_ind_r (RU m) hT eR : RU m (RS m Q)).
  have h := (@slice_transverse_orientation_open_iff R h2 N m U (Full N) hU (hFull N)
    (fun _ _=>Logic.I) Q hQ hO0 b v).
  have e a (ha:RU m a) : a=T -> Ori U hU a ha=Ori U hU T hT.
    by move=> ea; subst a; rewrite (Prop_irrelevance ha hT).
  have e0 := @e (RS m Q) hO0 eR.
  rewrite e0 in h.
  exact: iff_sym h.
have eLocal x : SU m T x -> F x=f x /\ DF x=D x /\ beta x=alpha x.
  by move=> hx; split; [exact: (@eF x (@hKV x hx))|split;
    [exact: (@eD x (@hKV x hx))|exact: (@eBeta x (@hKW x hx))]].
have hSource0 := @slice_transverse_open_fibre_source R h2 N n k U hU T hT f D z alpha
  Q hQ F DF beta eS eG eOri eLocal S hSource.
exists hPU, (RS k S).
exact: (conj hSflat (conj hAtP hSource0)).
Qed.
End OpenTheorem.
