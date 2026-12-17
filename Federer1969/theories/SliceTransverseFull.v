(** Federer (1969), 4.3.11, pp. 448–449: the weighted
    formula on the full Euclidean source space. The
    proof uses the submersion charts of 3.1.22, pp. 235–236,
    and the partition of unity of 3.1.13, pp. 224–225. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormClassZeroScalarProduct NormLocalLipschitzScalarProduct NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanSubmanifoldUP TangentConeUP EuclideanDistributionMeasureContext EuclideanBlockLinearMaps
  CompactSubmanifoldRectifiable RectifiableSetUP
  CompactSupportFunctionUP ExteriorGrading AlternatingPairing
  CurrentSpaces CurrentPointEvaluation CurrentSupportGeometry CurrentWholeSupportClosed CurrentDegreeTransport
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentCompactOpenAmbientVariation NormalCurrentsUP
  FlatCurrentsUP FlatCurrentUnion FlatCurrentFinite CurrentRectifiableSourceUP CurrentDensityArithmetic CurrentDensityAction
  LipschitzUP BorelFunctionUP RealMetricBackground MapSliceDefinition
  HausdorffMeasure HausdorffUpperMetricDensity HausdorffDimensionDrop MetricDensities
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic RegularMeasureUP MeasureIntegralUP
  MeasureIntegralGraphEquivalence RadonBorelRegularity BorelRegularMeasureUP SummableRealFunctionUP
  SliceTransverseBoundaryNull SliceTransverseTopBoundary SliceTransverseCompactBoundary
  SliceTransverseCompactChart SliceTransversePartition SliceTransverseCutChart SliceTransverseFibreField
  SliceTransverseWeight SliceTransverseWeightAlgebra SliceTransverseFiniteSum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FullTransverse.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation m := (n+k)%N.
Local Notation d := (k+n)%N.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation U := (fun _ : E N=>True).
Local Notation hU := (fun (x:E N) (_:True)=>@norm_full_domain_interior R (E N) (NX N) x).
Local Notation NC := (fun t:R^o=>`|t|).
Local Notation C q := (@current_space R h2 N U hU q).
Local Notation spt q := (@current_support R h2 N U hU q).
Local Notation sp := (@real_function_support R (XT N)).
Local Notation Flat q := (@is_flat_current R h2 N q U hU).
Local Notation Rep q := (@is_integration_representable_current R h2 N q U hU).
Local Notation H q := (@hausdorff_measure R (IT N) q).
Local Notation hH q := (@hausdorff_measure_is_measure R (IT N) q).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation Tr := (@current_degree_transport R h2 N U hU m d (addnC n k)).
Variables (T : C m) (hT : Rep m T).
Hypothesis (hTN : @is_normal_current R h2 N U hU m T) (hPositive : (0<m)%N).
Variables (alpha : E N->R) (f : E N->E n) (D : E N->Hom (E N) (E n)).
Hypotheses (hAlpha : norm_class_zero (NX N) NC U alpha)
  (hf : is_norm_class_one_field (NX N) (NX n) U f D).
Local Notation hl := (@norm_class_one_locally_metric_lipschitz R (E N) (E n) (NX N) (NX n)
  (hNX N) (hNX n) U f (ex_intro _ D hf)).
Local Notation Wt a ha := (@slice_transverse_weight R h2 N m U hU T hT a ha).
Local Notation Gw := (@CurrentOpenAmbientVariation.value R h2 N m U hU T hT).
Local Notation Bd := (@slice_transverse_boundary_support R h2 N m T).
Local Notation B := (sp alpha `&` Bd).
Variables (A O : set (XT N)) (I : finType) (L : I->set (XT N)).
Hypotheses (hA : @is_euclidean_submanifold R N m 1 A) (hTA : spt m T `<=` A)
  (hRank : forall x,sp alpha x -> spt m T x -> forall y,exists v,
    norm_tangent_cone (NX N) A x v /\ D x v=y)
  (hO : open O) (hBO : B `<=` O)
  (hLi : forall i,@is_euclidean_submanifold R N m.-1 1 (L i))
  (hCover : B `<=` \bigcup_i L i)
  (hClosure : forall i,O `&` @closure (XT N) (L i) `<=` L i)
  (hRankL : forall i x,B x -> L i x -> forall y,exists v,
    norm_tangent_cone (NX N) (L i) x v /\ D x v=y).
Variable c : R.
Hypothesis (hc : 0<c) (hCap : forall x,spt m T x -> (@upper_metric_density R (IT N) m Gw x<c%:E)%E).
Variable z : E n.
Local Notation Bz := (B `&` [set x | f x=z]).
Local Notation Field a := (@slice_transverse_fibre_field R h2 N n k f D z T hT a).
Local Notation At P hP S := (@is_map_slice_at R h2 N n k U hU f hl P hP z S).

(** Source for [federer_4_3_11_transverse_full]: the null
    boundary fibre and original weighted slice formula in
    Federer 4.3.11, pp. 448–449. *)
Theorem federer_4_3_11_transverse_full :
  H k Bz=0%E /\
  exists (hP : Flat d (Tr (Wt alpha hAlpha))) (S:C k),
    Flat k S /\ At (Tr (Wt alpha hAlpha)) hP S /\
    @is_current_rectifiable_source R h2 N k U hU (Field alpha) S.
Proof.
have hN := @slice_transverse_boundary_null R N n k U f D z hf I L Bz (@hLi)
  (fun x hx=>conj Logic.I hx.2) (fun x hx=>@hCover x hx.1)
  (fun i x hx=>@hRankL i x hx.1.1 hx.2) hPositive.
split; first exact: hN.
have hBK : @compact (XT N) B.
  have hBClosed : @closed (XT N) B.
    exact: (closedI (@real_function_support_closed R (XT N) alpha)
      (@slice_transverse_boundary_support_closed R h2 N m T)).
  have hBT : B `<=` spt m T.
    move=> x hx; exact: (@slice_transverse_boundary_support_subset R h2 N m T x hx.2).
  exact: (@subclosed_compact (XT N) B (spt m T) hBClosed hTN.2 hBT).
have hBk i : H m (B `&` L i)=0%E.
  have hInside : B `<=` interior O.
    by move=> x hx; exact: (open_nbhs_nbhs (conj hO (@hBO x hx))).
  have hC := @slice_transverse_compact_boundary_piece R (XT N) B (interior O) (L i) hBK hInside
    (fun x hx=>@hClosure i x (conj (interior_subset hx.1) hx.2)).
  have hCI : @compact (IT N) (B `&` L i).
    have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R N)) hC.
    by rewrite image_id in h.
  have hF := @compact_submanifold_measure_rectifiable R N m.-1 1 (L i) (B `&` L i)
    (leqnn 1%N) (@hLi i) (fun _ hx=>hx.2) hCI.
  have hlt : (m.-1 < m)%N by rewrite -{2}(prednK hPositive) ltnSn.
  exact: (@hausdorff_finite_mass_higher_degree_zero R (IT N) m.-1 m (B `&` L i) hlt hF.2).
have hBnull : H m B=0%E.
  have h := @measure_null_countable_union R (IT N) I (H m) (hH m) setT
    (fun i=>B `&` L i) (countableP setT) (fun i _=>hBk i).
  apply: (@measure_null_subset R (IT N) (H m) (hH m) _ _ _ h).
  move=> x hx; have [i _ hi] := @hCover x hx; by exists i; last split.
have hm := @current_open_ambient_variation_measure R h2 N m U hU T hT.
have hr := borel_regular_is_regular hm (radon_borel_regular hm
  (@current_compact_open_ambient_variation_radon R h2 N m U hU T hT hTN.2)).
have hDom E0 : E0 `<=` spt m T -> (Gw E0<=((2:R)^+m*c)%:E*H m E0)%E.
  move=> hS.
  exact: (@hausdorff_upper_metric_density_bound R (IT N) m Gw E0 c hm hr hc
    (fun x hx=>@hCap x (@hS x hx))).
pose X0 := sp alpha `&` spt m T.
have hX0 : @compact (XT N) X0.
  rewrite /X0 setIC; exact: compact_closedI hTN.2 (@real_function_support_closed R (XT N) alpha).
pose Pcover (O0:set (XT N)) := open O0 /\
  exists (K : set (XT N)) (V : set (XT m)) (Phi : E N->E m) (Psi : E m->E N)
      (J : E m->Hom (E m) (E N)),
    O0 `<=` K /\ compact K /\ open V /\
    @is_metric_lipschitz R (XT N) (XT m) U Phi /\
    @is_metric_lipschitz R (XT m) (XT N) (fun _=>True) Psi /\
    norm_class_one (NX N) (NX m) U Phi /\ is_norm_class_one_field (NX m) (NX N) (fun _=>True) Psi J /\
    Phi @` K `<=` V /\ (forall y,A y -> K y -> Psi (Phi y)=y) /\
    (forall u v,V u -> V v -> Psi u=Psi v -> u=v) /\
    (forall v,V v -> K (Psi v) -> Phi (Psi v)=v) /\
    forall v,V v -> [/\ A (Psi v), injective (J v), f (Psi v)=p v &
      hom_comp (D (Psi v)) (J v)=p /\ norm_tangent_cone (NX N) A (Psi v)=range (J v)].
have hXcover : X0 `<=` \bigcup_(O0 in Pcover) O0.
  move=> x hx.
  have [O0 [K [V [Phi [Psi [J hCompactData]]]]]] :=
    @slice_transverse_compact_chart R N n k U A f D hA hf x Logic.I (@hTA x hx.2) (@hRank x hx.1 hx.2).
  have [hO0 [hxO [hOK [hK [_ [hV hMaps]]]]]] := hCompactData.
  have [hPhiL [hPsiL [hPhi [hPsi [hKV [hInv [hInj [hPInv hFall]]]]]]]] := hMaps.
  exists O0; last exact: hxO.
  split; first exact: hO0.
  exists K,V,Phi,Psi,J.
  split=> //; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //;
    split=> //; split=> //; split=> //; split=> //.
  by move=> v hv; have [ha _ hi hp hD0] := @hFall v hv; split.
have [I0 [O0 [v [hv1 hv]]]] := @slice_transverse_finite_partition R N Pcover X0
  (fun O0 hO0=>hO0.1) hX0 hXcover.
pose a i x := alpha x*v i x.
have ha i : norm_class_zero (NX N) NC U (a i).
  have [_ _ _ hClass] := hv i.
  have hV0 : norm_class_zero (NX N) NC U (v i).
    exact: ((@norm_class_zeroP R (E N) R^o (NX N) NC (hNX N) (@scalar_absolute_value_norm R) U (v i)).1
      (hClass 0%N)).
  exact: (@norm_class_zero_scalar_product R (E N) R^o (NX N) NC (@scalar_absolute_value_norm R)
    U alpha (v i) hAlpha hV0).
have hAV i : sp (a i) `<=` sp (v i).
  apply: (@real_function_support_in_closed_set R (XT N) (a i) _ (@real_function_support_closed R (XT N) (v i)))=> x hx.
  by rewrite /a (real_function_zero_off_support hx) mulr0.
have hAA i : sp (a i) `<=` sp alpha.
  apply: (@real_function_support_in_closed_set R (XT N) (a i) _ (@real_function_support_closed R (XT N) alpha))=> x hx.
  by rewrite /a (real_function_zero_off_support hx) mul0r.
have hValueSupport i x : a i x!=0 -> sp (a i) x.
  move=> hx; apply: (@subset_closure (XT N) [set y : XT N | a i y<>0] x)=> e.
  by rewrite e eqxx in hx.
have hSum x : spt m T x -> alpha x=\sum_i a i x.
  move=> hx.
  transitivity (alpha x * \sum_(i : I0) v i x); last by rewrite /a big_distrr.
  case: (pselect (sp alpha x))=> hxa.
  - rewrite (@hv1 x (conj hxa hx)).
    change (alpha x = alpha x * 1).
    exact: esym (mulr1 (alpha x)).
  rewrite (@real_function_zero_off_support R (XT N) alpha x hxa).
  change ((0:R) = 0 * \sum_(i : I0) v i x).
  exact: esym (mul0r _).
have hPieces i : exists (S:C k) (hS:Flat d (Tr (Wt (a i) (ha i)))),
    Flat k S /\ At (Tr (Wt (a i) (ha i))) hS S /\
    @is_current_density_action R h2 N k (H k) (Field (a i)) S.
  have [hPC hVC hVO _] := hv i.
  have [hO0 [K [V [Phi [Psi [J hChartData]]]]]] := hPC.
  have [hOK [hK [hV [hPhiL [hPsiL [hPhi [hPsi hMaps]]]]]]] := hChartData.
  have [hKV [hInv [hInj [hPInv hChart]]]] := hMaps.
  have hCa : @compact (XT N) (sp (a i)).
    exact: (@subclosed_compact (XT N) _ _ (@real_function_support_closed R (XT N) (a i)) hVC (@hAV i)).
  have hCaO : sp (a i) `<=` O0 i := subset_trans (@hAV i) hVO.
  have hB0 : H m (Bd `&` [set x | a i x!=0])=0%E.
    apply: (@measure_null_subset R (IT N) (H m) (hH m) _ _ _ hBnull).
    by move=> x hx; split; [exact: (@hAA i x (@hValueSupport i x hx.2))|exact: hx.1].
  have hBz0 : H k ((Bd `&` [set x | a i x!=0]) `&` [set x | f x=z])=0%E.
    apply: (@measure_null_subset R (IT N) (H k) (hH k) _ _ _ hN).
    move=> x [hx hf0]; split; last exact: hf0.
    by split; [exact: (@hAA i x (@hValueSupport i x hx.2))|exact: hx.1].
  have hCharts v0 : V v0 -> [/\ A (Psi v0), injective (J v0), f (Psi v0)=p v0 &
      norm_tangent_cone (NX N) A (Psi v0)=range (J v0)].
    by move=> hv0; have [ha0 hi0 hp0 [_ ht]] := @hChart v0 hv0; split.
  have hTwo : (0<=(2:R)) by rewrite ler0n.
  have [S [hS [theta [beta [B0 hData]]]]] :=
    @slice_transverse_cut_chart R h2 N n k f z hl T hT hTN hPositive (a i) (ha i) A (O0 i) K V Phi Psi J
      hA hTA hO0 hOK hK hV hKV hPhiL hPsiL hPhi hPsi hInv hPInv hCharts hCa hCaO ((2:R)^+m*c)
      (mulr_ge0 (exprn_ge0 m hTwo) (ltW hc)) hDom hB0 hBz0.
  have [hSF [hAt [hTheta [hBeta [hBImg [hBetaN hSupportData]]]]]] := hData.
  have [hBetaOn [hVan [hPoint hAction]]] := hSupportData.
  have hFrom x : ([set y:E N | f y=z /\ spt m T y] `&` [set y | a i y!=0]) x -> ~Bz x ->
      [/\ V (Phi x), Psi (Phi x)=x, beta (Phi x)=a i x & ~B0 (Phi x)].
    move=> [[hXz hxT] hxA] hxBz.
    have hxS := @hValueSupport i x hxA.
    have hxK := @hOK x (@hCaO x hxS).
    have hxV : V (Phi x) by apply: hKV; exists x.
    have ex := @hInv x (@hTA x hxT) hxK.
    split=> //; first exact: (@hBetaN x hxT hxA).
    move=> hxB.
    have [y [hy hyK] ey] := @hBImg _ hxB.
    have hyT := @slice_transverse_boundary_support_subset R h2 N m T y hy.
    have e : y=x by rewrite -(@hInv y (@hTA y hyT) hyK) ey ex.
    rewrite e in hy; apply: hxBz; split; last exact: hXz.
    by split; first exact: (@hAA i x hxS).
  have hLipI : @is_metric_lipschitz R (IT m) (IT N) (fun _=>True) Psi.
    have [M [hM0 hM]] := hPsiL.
    exists M; split; first exact: hM0.
    split; first exact: hM.1.
    move=> x y _ _; have h := hM.2 x y Logic.I Logic.I.
    rewrite !real_norm_metric_distanceE in h.
    rewrite !inner_metric_distanceE; exact h.
  have hCh v0 : V v0 -> [/\ injective (J v0), f (Psi v0)=p v0 &
      hom_comp (D (Psi v0)) (J v0)=p].
    by move=> hv0; have [_ hi hp [hD0 _]] := @hChart v0 hv0; split.
  have hAct := @slice_transverse_fibre_field_action R h2 N n k f D z T hT (a i)
    Phi Psi J V B0 Bz theta beta hPsi hLipI hInj hCh hTheta hBeta hN hFrom
    (fun u hu=>conj (@hBetaOn u hu).1 (@hBetaOn u hu).2.1) hVan hPoint S hAction.
  by exists S,hS; split=> //; split.
have [S hS] := choice hPieces.
have hP i : Flat d (Tr (Wt (a i) (ha i))).
  by have [hFlat _] := hS i.
have hP0 i : Flat k (S i) /\ At (Tr (Wt (a i) (ha i))) (hP i) (S i) /\
    @is_current_density_action R h2 N k (H k) (Field (a i)) (S i).
  have [hFlat hData] := hS i.
  by rewrite (Prop_irrelevance hFlat (hP i)) in hData.
have [hSF hSlice] := @slice_transverse_finite_sum R h2 N n k U hU f hl z I0
  (fun i=>Tr (Wt (a i) (ha i))) S hP (fun i=>(hP0 i).2.1).
pose Z := \sum_i S i.
have eqW := @slice_transverse_weight_sum R h2 N m U hU T hT I0 a ha alpha hAlpha hSum.
have eW : Tr (Wt alpha hAlpha)=\sum_i Tr (Wt (a i) (ha i)).
  by rewrite eqW (linear_sum (hom_as_linear Tr)).
pose Pred (Q:C d) := exists hQ:Flat d Q, At Q hQ Z.
have hPW : Pred (\sum_i Tr (Wt (a i) (ha i))) by exists hSF.
have [hS0 hAt0] := eq_ind_r Pred hPW eW.
exists hS0,Z; split.
- rewrite /Z; apply: (big_ind (Flat k)).
  + exact: (@flat_current_zero R h2 N k U hU).
  + move=> x y hx hy; have h := @flat_current_linear_combination R h2 N k U hU 1 x y hx hy.
    by rewrite scale1r in h.
  by move=> i _; exact: (hP0 i).1.
split; first exact: hAt0.
move=> psi.
have h := @current_density_finite_sum_action R h2 N k (H k) (hH k) I0
  (fun i=>Field (a i)) S (fun i=>(hP0 i).2.2) psi.
have e x : \sum_i (Field (a i)) x=Field alpha x.
  rewrite /slice_transverse_fibre_field.
  case: (pselect (f x = z /\ spt m T x))=> hx.
  - by rewrite -scaler_suml -(@hSum x hx.2).
  by apply: big1=> i _.
apply: (measure_integral_graph_equivalent _ h)=> x t.
by rewrite !real_total_integrand_graph e.
Qed.
End FullTransverse.
