(** Federer (1969), 4.3.11, pp. 448–449. The integral
    weighted slice on an open set follows by compact
    inclusion and restriction, with the original
    fibre integer values. Use 4.1.14, pp. 370–372,
    and 4.3.1, pp. 435–437, for the matching slices. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormClassOneUP
  NormRegularity NormClassHigherRestriction NormLocalLipschitzScalarProduct
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanSubmanifoldUP TangentConeUP CompactSupportFunctionUP
  CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentOpenRestriction CurrentIntegrationCriterion
  CurrentDegreeTransport CurrentDegreeTransportSupport CurrentOpenAmbientVariationSealed CurrentSupportGeometry
  CurrentApproximationOpenRestriction
  CurrentLipschitzPushforwardUP CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardBoundary
  CurrentLipschitzPushforwardBasic CurrentLipschitzCompactImage CurrentOpenIdentitySmooth
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBoundary CurrentLocallyFlatBoundary
  NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentUnionInclusions IntegralCurrentMonotone
  AdmissibleDeformationRectifiableIndex SmoothCompactSet CompactLipschitzRetractEnlargement
  LipschitzUP LipschitzBasic ClassOneCompactGlobalLipschitzRepresentative CurrentMapDifferential
  FlatCurrentsUP FlatCurrentBoundary FlatCurrentFinite FlatChainLocalisationTransfer
  MetricDensities VitaliNonmeasurableSet MapSliceDefinition MapSliceImage MapSliceSliceLaws SlicePropertiesDegreeLocal
  SliceIntegralOpenClasses SliceTransverseInclusion SliceTransverseOpenSlice
  SliceTransverseScalarExtension SliceTransverseClassOneScalarExtension
  SliceTransverseWeight SliceTransverseWeightAlgebra SliceTransverseWeightImage
  SliceTransverseIntegralCutFull.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenIntegralCut.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N j k : nat.
Local Notation n := (j.+1).
Local Notation d := (k+j)%N.
Local Notation m := (d.+1).
Local Notation p := (k+n)%N.
Local Notation q := (n+k)%N.
Local Notation E a := (R_n R a).
Local Notation X := (E N).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation Full a := (fun _ : E a=>True).
Local Notation hFull a := (fun (x : E a) (_ : True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation NC := (fun t:R^o=>`|t|).
Local Notation sp := (@real_function_support R (XT N)).
Variable U : set (XT N).
Hypothesis hU : forall x, U x -> norm_domain_interior (NX N) U x.
Local Notation CU a := (@current_space R h2 N U hU a).
Local Notation CF a := (@current_space R h2 N (Full N) (hFull N) a).
Local Notation RU a := (@is_integration_representable_current R h2 N a U hU).
Local Notation RF a := (@is_integration_representable_current R h2 N a (Full N) (hFull N)).
Local Notation IU a := (@is_integral_current R h2 N U hU a).
Local Notation IF a := (@is_integral_current R h2 N (Full N) (hFull N) a).
Local Notation FU a := (@is_flat_current R h2 N a U hU).
Local Notation FF a := (@is_flat_current R h2 N a (Full N) (hFull N)).
Local Notation sU a := (@current_support R h2 N U hU a).
Local Notation sF a := (@current_support R h2 N (Full N) (hFull N) a).
Local Notation bdU a := (@current_boundary R h2 N a U hU).
Local Notation bdF a := (@current_boundary R h2 N a (Full N) (hFull N)).
Local Notation GU a T hT := (@CurrentOpenAmbientVariation.value R h2 N a U hU T hT).
Local Notation GF a T hT := (@CurrentOpenAmbientVariation.value R h2 N a (Full N) (hFull N) T hT).
Local Notation hUF := (fun (x : X) (_ : U x)=>Logic.I).
Local Notation idLoc := (@slice_transverse_identity_local R N U hU).
Local Notation Inc a := (@CurrentFlatLipschitzPushforward.value R h2 N N a U (Full N)
  hU (hFull N) (fun x : X=>x) hUF idLoc).
Local Notation RS a := (@current_open_restriction R h2 N a U (Full N) hU (hFull N) hUF).
Local Notation TrU := (@current_degree_transport R h2 N U hU m p (esym (addnS k j))).
Local Notation TrF := (@current_degree_transport R h2 N (Full N) (hFull N) m p (esym (addnS k j))).
Local Notation Loc A := (@is_locally_metric_lipschitz R (XT N) (XT n) A).
Local Notation AtU f hf T hT z S := (@is_map_slice_at R h2 N n k U hU f hf T hT z S).

(** Source for [cut_open_slice_map_agreement]: supporting step for the
    integral weighted slice on an arbitrary open domain in Federer 4.3.11, p.
    449, with the integer-valued fibre hypothesis. *)
Local Lemma cut_open_slice_map_agreement f g (hf : Loc U f) (hg : Loc U g)
    (T : CU p) (hT : FU p T) (z : XT n) (S : CU k) :
  (forall x,sU p T x -> f x=g x) -> AtU f hf T hT z S -> AtU g hg T hT z S.
Proof.
move=> hA hAt psi.
have eQ : (fun r=>@current_value R h2 N U hU k
    (@map_slice_ball_quotient R h2 N n k U hU f hf T hT z r) psi)=
    (fun r=>@current_value R h2 N U hU k
    (@map_slice_ball_quotient R h2 N n k U hU g hg T hT z r) psi).
  apply: funext=> r; rewrite !map_slice_ball_quotient_value /map_slice_functional.
  by rewrite (@slice_degree_image_agreement R h2 N n k U hU f g hf hg T hT psi hA).
have h := hAt psi; by rewrite eQ in h.
Qed.

(** Source for [cut_open_full_interior_index]: supporting step for the
    integral weighted slice on an arbitrary open domain in Federer 4.3.11, p.
    449, with the integer-valued fibre hypothesis. *)
Local Lemma cut_open_full_interior_index a (K : smooth_compact_set (hNX N) (Full N)) (Q : CF a) :
  IF a Q -> (forall x,sF a Q x -> norm_domain_interior (NX N) (smooth_compact_carrier K) x) ->
  @is_integral_current_supported_in R h2 N (Full N) (hFull N) a K Q.
Proof.
case: a Q=> [|a] Q [L hQ] hSup.
- exact: (@rectifiable_current_interior_index R h2 N (Full N) (hFull N) 0%N K Q (ex_intro _ L hQ) hSup).
split.
- exact: (@rectifiable_current_interior_index R h2 N (Full N) (hFull N) a.+1 K Q (ex_intro _ L hQ.1) hSup).
apply: (@rectifiable_current_interior_index R h2 N (Full N) (hFull N) a K (bdF a Q) (ex_intro _ L hQ.2)).
move=> x hx; exact: (@hSup x (@current_boundary_support_subset R h2 N a (Full N) (hFull N) Q x hx)).
Qed.

Variable (T : CU m) (hTI : IU m T).
Let hNT := @integral_current_is_normal R h2 N m U hU T hTI.
Local Notation hRep := hNT.1.1.
Local Notation hBRep := hNT.1.2.
Variables (alpha : X->R) (f : X->E n) (D : X->Hom X (E n)).
Hypotheses (hAlpha : norm_class_one (NX N) NC U alpha)
  (hf : is_norm_class_one_field (NX N) (NX n) U f D).
(** Source for [cut_open_alpha_continuous]: supporting step for the integral
    weighted slice on an arbitrary open domain in Federer 4.3.11, p. 449, with
    the integer-valued fibre hypothesis. *)
Local Lemma cut_open_alpha_continuous : norm_class_zero (NX N) NC U alpha.
Proof. by have [Da ha] := hAlpha; exact: norm_class_one_zero ha. Qed.
Local Notation hAlpha0 := cut_open_alpha_continuous.
Local Notation hl := (@norm_class_one_locally_metric_lipschitz R X (E n) (NX N) (NX n)
  (hNX N) (hNX n) U f (ex_intro _ D hf)).
Local Notation Wt g hg := (@slice_transverse_weight R h2 N m U hU T hRep g hg).
Local Notation P0 := (TrU (Wt alpha hAlpha0)).
Local Notation B := (sp alpha `&` sU d (bdU d T)).
Variables (A O : set (XT N)) (I : finType) (L : I->set (XT N)).
Hypotheses (hA : @is_euclidean_submanifold R N q 1 A) (hTA : sU m T `<=` A)
  (hRank : forall x,sp alpha x -> sU m T x -> forall y,exists v,
    norm_tangent_cone (NX N) A x v /\ D x v=y)
  (hO : open O) (hBO : B `<=` O)
  (hLi : forall i,@is_euclidean_submanifold R N q.-1 1 (L i))
  (hCover : B `<=` \bigcup_i L i)
  (hClosure : forall i,O `&` @closure (XT N) (L i) `<=` L i)
  (hRankL : forall i x,B x -> L i x -> forall y,exists v,
    norm_tangent_cone (NX N) (L i) x v /\ D x v=y).
Variable c : R.
Hypotheses (hc : 0<c)
  (hCapM : forall x,sU m T x -> (@upper_metric_density R (IT N) m (GU m T hRep) x<c%:E)%E)
  (hCapB : forall x,B x -> (@upper_metric_density R (IT N) d (GU d (bdU d T) hBRep) x<c%:E)%E).
Variable z : XT n.
Hypothesis hInteger : forall x, f x=z -> sp alpha x -> sU m T x -> @real_integers R (alpha x).

(** Source for [federer_4_3_11_transverse_integral]: the
    integral assertion in Federer 4.3.11, p. 449,
    for an integer-valued multiplier on the fibre.
    The open restriction of the compact integral
    slice is the original slice by 4.3.1, p. 437. *)
Theorem federer_4_3_11_transverse_integral (hP : FU p P0) (S : CU k) :
  AtU f hl P0 hP z S -> IU k S.
Proof.
move=> hAtS.
have [K0 hTK0] := hTI.
have [K [hKI hK]] := @compact_lipschitz_retract_enlargement R N U hU K0.
have hK0 : smooth_compact_carrier K0 `<=` smooth_compact_carrier K.
  move=> x hx; exact: (@norm_domain_interior_member R X (NX N) (hNX N)
    (smooth_compact_carrier K) x (@hKI x hx)).
have hTK := @integral_current_compact_monotone R h2 N U hU K0 K hK0 m T hTK0.
have hTS0 := (@integral_current_normal_supported R h2 N U hU K0 m T hTK0).2.
have hTS := subset_trans hTS0 hK0.
have hTKF := @supported_normal_current_is_flat R h2 N m U hU K T (conj hNT hTS).
pose hTF := (ex_intro _ K hTKF : FU m T).
pose Q := Inc m T hTF.
pose KF := @current_compact_index_in_open R N U (Full N) K (fun _ _=>Logic.I).
have hKF := @slice_integral_ambient_retract R N U hU K hK.
have eId : @flat_chain_localisation_identity_lipschitz R N U hU=idLoc := Prop_irrelevance _ _.
have hQI := @slice_integral_open_push_integral R h2 N U hU K m T hTF hTK.
rewrite eId in hQI.
pose hQN := (@integral_current_normal_supported R h2 N (Full N) (hFull N) KF m Q hQI).1.
pose hQ := hQN.1.1.
pose hBQ := hQN.1.2.
have [_ eS] := @slice_transverse_compact_inclusion_exact R h2 N U hU m T hTF.
have eG := @slice_transverse_compact_inclusion_variation R h2 N U hU m T hTF hRep hQ.
have eBd := @slice_transverse_inclusion_boundary_support R h2 N U hU m T hTF.
change (sF d (bdF d Q)=sU d (bdU d T)) in eBd.
pose hBT := @flat_current_boundary R h2 N d U hU T hTF.
have eBdQ := @current_flat_lipschitz_pushforward_boundary R h2 N N d U (Full N) hU (hFull N)
  (fun x:X=>x) hUF idLoc T hTF hBT.
have hBV (P : CF d) (hP0 : RF d P) : P=Inc d (bdU d T) hBT ->
    GF d P hP0=GU d (bdU d T) hBRep.
  move=> e; subst P.
  exact: (@slice_transverse_compact_inclusion_variation R h2 N U hU d (bdU d T) hBT hBRep hP0).
have eBV := @hBV (bdF d Q) hBQ eBdQ.
have [g [V [hV [hKV [hVU [_ [hg [eF eFmap]]]]]]]] :=
  @class_one_compact_global_lipschitz_representative R N n U hU K f (ex_intro _ D hf).
have [Dg hDg] := hg.
have eD x : V x -> Dg x=D x.
  move=> hx.
  have h1 := @current_map_differential_unique R N n (Full N) g x (Dg x) (norm_class_one_differential hDg Logic.I).
  have h2D := @current_map_differential_unique R N n U f x (D x) (norm_class_one_differential hf (@hVU x hx)).
  exact: (etrans (esym h1) (etrans (@eFmap x hx) h2D)).
have [beta [W [hW [hKW [hWU [hBeta1 eBeta]]]]]] :=
  @slice_transverse_compact_class_one_scalar_extension R N U hU K alpha hAlpha.
pose BF := sp beta `&` sF d (bdF d Q).
have hBTU : sU d (bdU d T) `<=` sU m T := @current_boundary_support_subset R h2 N d U hU T.
have eB : BF=B.
  rewrite /BF eBd; apply/seteqP; split=> x [hx hBd];
    have hPoint := @hKW x (@hTS x (@hBTU x hBd));
    have h := @slice_transverse_support_agreement R (XT N) beta alpha W hW eBeta x hPoint.
  - exact: (conj (h.1 hx) hBd).
  exact: (conj (h.2 hx) hBd).
have hRankF x : sp beta x -> sF m Q x -> forall y,exists v,
    norm_tangent_cone (NX N) A x v /\ Dg x v=y.
  move=> hb hQ0 y; have hx : sU m T x by rewrite -eS.
  have ha := (@slice_transverse_support_agreement R (XT N) beta alpha W hW eBeta x (@hKW x (@hTS x hx))).1 hb.
  rewrite (@eD x (@hKV x (@hTS x hx))); exact: (@hRank x ha hx y).
have hRankLF i x : BF x -> L i x -> forall y,exists v,
    norm_tangent_cone (NX N) (L i) x v /\ Dg x v=y.
  move=> hx hL y; rewrite eB in hx.
  rewrite (@eD x (@hKV x (@hTS x (@hBTU x hx.2)))); exact: (@hRankL i x hx hL y).
have hCapF x : sF m Q x -> (@upper_metric_density R (IT N) m (GF m Q hQ) x<c%:E)%E.
  rewrite eS eG=> hx; exact: (@hCapM x hx).
have hCapBF x : BF x -> (@upper_metric_density R (IT N) d (GF d (bdF d Q) hBQ) x<c%:E)%E.
  rewrite eB eBV=> hx; exact: (@hCapB x hx).
have hIntF x : g x=z -> sp beta x -> sF m Q x -> @real_integers R (alpha x).
  move=> hx hb hQ0; have hTT : sU m T x by rewrite -eS.
  have hTK0' := @hTS x hTT.
  have hS0 := (@slice_transverse_support_agreement R (XT N) beta alpha W hW eBeta x (@hKW x hTK0')).1 hb.
  have hz : f x=z by rewrite -(@eF x (@hKV x hTK0')).
  exact: (@hInteger x hz hS0 hTT).
have hIntBeta x : g x=z -> sp beta x -> sF m Q x -> @real_integers R (beta x).
  move=> hx hb hQ0; have hTT : sU m T x by rewrite -eS.
  rewrite (@eBeta x (@hKW x (@hTS x hTT))); exact: (@hIntF x hx hb hQ0).
have hQA : sF m Q `<=` A by rewrite eS.
have hBOF : BF `<=` O by rewrite eB.
have hCoverF : BF `<=` \bigcup_i L i by rewrite eB.
have [_ [hPF [S1 hSliceF]]] := @federer_4_3_11_transverse_integral_full R h2 N j k KF hKF Q hQI
  beta g Dg hBeta1 hDg A O I L hA hQA hRankF hO hBOF (@hLi) hCoverF (@hClosure)
  hRankLF c hc hCapF hCapBF z hIntBeta.
have hAt1 := hSliceF.1.
have hI1 := hSliceF.2.2.
pose hBeta := @slice_transverse_cut_scalar_continuous R N beta hBeta1.
pose hBetaU := @norm_class_zero_open_restriction R X R^o (NX N) NC (Full N) U beta (subsetT _) hU hBeta.
pose Qw := @slice_transverse_weight R h2 N m (Full N) (hFull N) Q hQ beta hBeta.
pose Qp := TrF Qw.
pose Pb := Wt beta hBetaU.
pose hPb := (ex_intro _ K (@slice_transverse_weight_flat R h2 N m U hU T hRep beta hBetaU K hTKF) : FU m Pb).
have ePb : Pb=Wt alpha hAlpha0.
  apply: (@slice_transverse_weight_agrees_on_support R h2 N m U hU T hRep beta alpha hBetaU hAlpha0).
  by move=> x hx; exact: (@eBeta x (@hKW x (@hTS x hx))).
have hClassId := (@norm_class_firstP R X X (NX N) (NX N) (hNX N) (hNX N) U (fun x:X=>x)).1
  (@current_open_identity_smooth R N U hU 1%N).
have eW := @slice_transverse_weight_image R h2 N N m U (Full N) hU (hFull N)
  (fun x : X=>x) hUF idLoc hClassId K T hRep hTKF beta hBeta hBetaU hQ.
have eQw : RS m Qw=Wt alpha hAlpha0.
  change (Inc m Pb hPb=Qw) in eW; rewrite -eW.
  exact: (etrans (@slice_transverse_compact_inclusion_exact R h2 N U hU m Pb hPb).1 ePb).
have eRp : RS p Qp = P0.
  by rewrite /Qp (@slice_transverse_open_degree_restriction R h2 N U hU m p (esym (addnS k j)) Qw) eQw.
have hQwS : sF p Qp `<=` sU m T.
  rewrite /Qp current_degree_transport_support -eS.
  exact: (@slice_transverse_weight_support R h2 N m (Full N) (hFull N) Q hQ beta hBeta).
have hQwU : sF p Qp `<=` U by move=> x hx; exact: (@hQwS x hx).1.
pose hP0 := (eq_ind_r (FU p) hP eRp : FU p (RS p Qp)).
pose hFL := @norm_class_one_locally_metric_lipschitz R X (E n) (NX N) (NX n) (hNX N) (hNX n)
  (Full N) g (ex_intro _ Dg hDg).
have hAt0 := @slice_transverse_open_slice R h2 N n k (Full N) U (hFull N) hU hUF g hFL Qp hPF hP0 hQwU z S1 hAt1.
pose hFUL := (@metric_local_lipschitz_domain_restriction R (XT N) (XT n) (Full N) U g hUF hFL).
have hEqAt (P : CU p) (hS : FU p P) : P = P0 -> AtU g hFUL P hS z (RS k S1) ->
    AtU g hFUL P0 hP z (RS k S1).
  move=> e; subst P; by rewrite (Prop_irrelevance hS hP).
have hAtG := @hEqAt (RS p Qp) hP0 eRp hAt0.
have hAtF := @cut_open_slice_map_agreement g f hFUL hl P0 hP z (RS k S1)
  (fun x hx=>ltac:(rewrite current_degree_transport_support in hx; apply: eF; apply: hKV; apply: hTS;
    exact: (@slice_transverse_weight_support R h2 N m U hU T hRep alpha hAlpha0 x hx))) hAtG.
have eS0 := @map_slice_at_unique R h2 N n k U hU f hl P0 hP z S (RS k S1) hAtS hAtF.
rewrite eS0; exists K.
apply: (@slice_integral_open_restrict_integral R h2 N U hU K k S1).
apply: (@cut_open_full_interior_index k KF S1 hI1)=> x hx.
have hS' := (@federer_4_3_1_slice_support R h2 N n (Full N) (hFull N) g hFL k Qp hPF z S1 hAt1 x hx).2.
exact: (@hKI x (@hTS0 x (@hQwS x hS'))).
Qed.
End OpenIntegralCut.
