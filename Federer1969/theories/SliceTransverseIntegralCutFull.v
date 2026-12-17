(** Federer (1969), 4.3.11, pp. 448–449. The original
    Hausdorff formula gives an integral slice when the
    multiplier has integer values on the relevant fibre.
    Apply the transverse estimate to the original mass
    and boundary before assembling the regular cuts. *)
From mathcomp Require Import all_boot all_order all_algebra ssrint finmap boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormClassOneUP
  NormRegularity NormLocalLipschitzScalarProduct HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanSubmanifoldUP TangentConeUP ExteriorGrading CompactSupportFunctionUP
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion CurrentDegreeTransport CurrentDegreeTransportIdentity
  CurrentDegreeTransportComposition CurrentDegreeTransportSupport CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentCompactOpenAmbientVariation NormalCurrentsUP NormalCurrentDegreeTransport
  NormalCurrentBoundary IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentMonotone
  SmoothCompactSet LipschitzUP LipschitzNeighbourhoodRetractUP
  EuclideanLebesgueDimensions HausdorffMeasure MetricDensities MeasureUP MeasureBasic
  BorelRegularMeasureUP RadonBorelRegularity RegularMeasureUP VitaliNonmeasurableSet
  FlatCurrentsUP MapSliceDefinition CurrentDensityAction
  SliceTransverseTopBoundary SliceTransverseFibreField SliceTransverseWeight SliceTransverseProjectedVariation
  SliceTransverseFull SliceTransverseIntegralCutProjection SliceTransverseIntegralCutAssembly.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TransverseFullIntegral.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable N : nat.
Local Notation X a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation U := (fun _ : X N=>True).
Local Notation hU := (fun x : X N=>fun _ : True=>@norm_full_domain_interior R (X N) (NX N) x).
Local Notation C a := (@current_space R h2 N U hU a).
Local Notation Rep a := (@is_integration_representable_current R h2 N a U hU).
Local Notation Int a := (@is_integral_current R h2 N U hU a).
Local Notation J a := (@is_integral_current_supported_in R h2 N U hU a).
Local Notation spt a := (@current_support R h2 N U hU a).
Local Notation Flat a := (@is_flat_current R h2 N a U hU).
Local Notation Tr a b e := (@current_degree_transport R h2 N U hU a b e).
Local Notation sp := (@real_function_support R (XT N)).
Local Notation NC := (fun t:R^o=>`|t|).
Local Notation Gamma a T hT := (@CurrentOpenAmbientVariation.value R h2 N a U hU T hT).
Local Notation Wt d T hT a ha := (@slice_transverse_weight R h2 N d U hU T hT a ha).
Local Notation Bd a := (@slice_transverse_boundary_support R h2 N a).

(** Source for [cut_full_transported_rep]: supporting step for the variation
    and weighted action on a transverse chart in Federer 4.3.11, pp. 448–449,
    in the proof of the corrected integral conclusion. *)
Local Lemma cut_full_transported_rep a b (e : a=b) (Q : C a) : Rep a Q -> Rep b (Tr a b e Q).
Proof. by case: b / e; rewrite current_degree_transport_identity. Qed.

(** Source for [cut_full_transported_boundary]: supporting step for the
    variation and weighted action on a transverse chart in Federer 4.3.11, pp.
    448–449, in the proof of the corrected integral conclusion. *)
Local Lemma cut_full_transported_boundary d b (e : d.+1=b) (Q : C d.+1) :
  Bd b (Tr d.+1 b e Q)=spt d (@current_boundary R h2 N d U hU Q).
Proof. by case: b / e; rewrite current_degree_transport_identity. Qed.

(** Source for [cut_full_transported_variation]: supporting step for the
    variation and weighted action on a transverse chart in Federer 4.3.11, pp.
    448–449, in the proof of the corrected integral conclusion. *)
Local Lemma cut_full_transported_variation a b (e : a=b) (Q : C a) (hQ : Rep a Q)
    (hP : Rep b (Tr a b e Q)) : Gamma b (Tr a b e Q) hP=Gamma a Q hQ.
Proof.
case: b / e in hP *; rewrite current_degree_transport_identity in hP *.
by rewrite (Prop_irrelevance hP hQ).
Qed.

(** Source for [cut_full_transported_weight]: supporting step for the
    variation and weighted action on a transverse chart in Federer 4.3.11, pp.
    448–449, in the proof of the corrected integral conclusion. *)
Local Lemma cut_full_transported_weight a b (e : a=b) (Q : C a) (hQ : Rep a Q)
    (hP : Rep b (Tr a b e Q)) (g : X N->R) (hg : norm_class_zero (NX N) NC U g) :
  Wt b (Tr a b e Q) hP g hg=Tr a b e (Wt a Q hQ g hg).
Proof.
case: b / e in hP *; rewrite !current_degree_transport_identity in hP *.
by rewrite (Prop_irrelevance hP hQ).
Qed.

(** Source for [cut_full_variation_regular]: supporting step for the variation
    and weighted action on a transverse chart in Federer 4.3.11, pp. 448–449,
    in the proof of the corrected integral conclusion. *)
Local Lemma cut_full_variation_regular a (Q : C a) (hQ : Rep a Q) :
  @compact (XT N) (spt a Q) -> is_measure (Gamma a Q hQ) /\
  is_regular_measure (Gamma a Q hQ).
Proof.
move=> hC.
have hm := @current_open_ambient_variation_measure R h2 N a U hU Q hQ.
have hR := @current_compact_open_ambient_variation_radon R h2 N a U hU Q hQ hC.
split; first exact hm.
exact: (borel_regular_is_regular hm (radon_borel_regular hm hR)).
Qed.

Variables j k : nat.
Local Notation n := (j.+1).
Local Notation d := (k+j)%N.
Local Notation m := (d.+1).
Local Notation q := (n+k)%N.
Local Notation p := (k+n)%N.
Local Notation H a := (@hausdorff_measure R (IT N) a).
Local Notation bd := (@current_boundary R h2 N d U hU).
Variable K : smooth_compact_set (hNX N) U.
Hypothesis hK : @is_metric_lipschitz_neighbourhood_retract R (XT N) U (smooth_compact_carrier K).
Variable (T : C m) (hT : J m K T).
Let hNT := (@integral_current_normal_supported R h2 N U hU K m T hT).1.
Local Notation hRep := hNT.1.1.
Local Notation hBRep := hNT.1.2.
(** Source for [cut_full_source_degree]: supporting step for the variation and
    weighted action on a transverse chart in Federer 4.3.11, pp. 448–449, in
    the proof of the corrected integral conclusion. *)
Local Lemma cut_full_source_degree : m=q.
Proof. by rewrite addSn addnC. Qed.
Local Notation eqM := cut_full_source_degree.
Local Notation Q := (Tr m q eqM T).
Let hQ := @cut_full_transported_rep m q eqM T hRep.
Let hNQ := (@normal_current_degree_transport R h2 N U hU m q eqM T).1 hNT.
Local Notation edBook := (esym (addnS k j)).
Variables (alpha : X N->R) (f : X N->X n) (D : X N->Hom (X N) (X n)).
Hypotheses (hAlpha : norm_class_one (NX N) NC U alpha)
  (hf : is_norm_class_one_field (NX N) (NX n) U f D).
(** Source for [slice_transverse_cut_scalar_continuous]:
    the class-one weight in Federer 4.3.11, p. 448,
    is continuous by the definition in 3.1.1, p. 210. *)
Lemma slice_transverse_cut_scalar_continuous : norm_class_zero (NX N) NC U alpha.
Proof. by have [D0 hD0] := hAlpha; exact: norm_class_one_zero hD0. Qed.
Local Notation hAlpha0 := slice_transverse_cut_scalar_continuous.
Local Notation hl := (@norm_class_one_locally_metric_lipschitz R (X N) (X n) (NX N) (NX n)
  (hNX N) (hNX n) U f (ex_intro _ D hf)).
Local Notation WB := (sp alpha `&` spt d (bd T)).
Variables (A O : set (XT N)) (I : finType) (L : I->set (XT N)).
Hypotheses (hA : @is_euclidean_submanifold R N q 1 A) (hTA : spt m T `<=` A)
  (hRank : forall x,sp alpha x -> spt m T x -> forall y,exists v,
    norm_tangent_cone (NX N) A x v /\ D x v=y)
  (hO : open O) (hBO : WB `<=` O)
  (hLi : forall i,@is_euclidean_submanifold R N (q.-1) 1 (L i))
  (hCover : WB `<=` \bigcup_i L i)
  (hClosure : forall i,O `&` @closure (XT N) (L i) `<=` L i)
  (hRankL : forall i x,WB x -> L i x -> forall y,exists v,
    norm_tangent_cone (NX N) (L i) x v /\ D x v=y).
Variable c : R.
Hypotheses (hc : 0<c)
  (hCapM : forall x,spt m T x -> (@upper_metric_density R (IT N) m (Gamma m T hRep) x<c%:E)%E)
  (hCapB : forall x,WB x -> (@upper_metric_density R (IT N) d (Gamma d (bd T) hBRep) x<c%:E)%E).
Variable z : XT n.
Hypothesis hInteger : forall x, f x=z -> sp alpha x -> spt m T x -> @real_integers R (alpha x).
Local Notation Phi g := (@slice_transverse_fibre_field R h2 N n k f D z Q hQ g).
Local Notation At P hP S := (@is_map_slice_at R h2 N n k U hU f hl P hP z S).
Local Notation Act g := (@is_current_density_action R h2 N k (H k) (Phi g)).
Local Notation WC g hg := (Tr m p edBook (Wt m T hRep g hg)).

(** Source for [cut_full_weighted]: supporting step for the variation and
    weighted action on a transverse chart in Federer 4.3.11, pp. 448–449, in
    the proof of the corrected integral conclusion. *)
Local Lemma cut_full_weighted (g : X N->R) (hg : norm_class_zero (NX N) NC U g) :
  sp g `<=` sp alpha ->
  H k (sp g `&` spt d (bd T) `&` [set x | f x=z])=0%E /\
  exists (hP : Flat p (WC g hg)) (S:C k), Flat k S /\ At (WC g hg) hP S /\ Act g S.
Proof.
move=> hGS.
have eS := @current_degree_transport_support R h2 N U hU m q eqM T.
have eB := @cut_full_transported_boundary d q eqM T.
have eG := @cut_full_transported_variation m q eqM T hRep hQ.
have hPos : (0<q)%N by rewrite addSn.
have hTQA : spt q Q `<=` A by rewrite eS.
have hCap x : spt q Q x -> (@upper_metric_density R (IT N) q (Gamma q Q hQ) x<c%:E)%E.
  rewrite eS eG -{1}eqM; exact: (@hCapM x).
have hSub : sp g `&` Bd q Q `<=` WB.
  rewrite eB; by move=> x [hx hY]; split; [exact: hGS x hx|exact: hY].
have hGQ x : spt q Q x -> spt m T x by rewrite eS.
have [hNull [hP [S hSlice]]] := @federer_4_3_11_transverse_full R h2 N n k Q hQ hNQ hPos
  g f D hg hf A O I L hA hTQA
  (fun x hx hQ0=>@hRank x (@hGS x hx) (@hGQ x hQ0)) hO (subset_trans hSub hBO)
  (@hLi) (subset_trans hSub hCover) (@hClosure)
  (fun i x hx=>@hRankL i x (@hSub x hx)) c hc hCap z.
split; first by rewrite eB in hNull.
have eW := @cut_full_transported_weight m q eqM T hRep hQ g hg.
have eTr : eq_trans eqM (addnC n k) = edBook := Prop_irrelevance _ _.
have e : Tr q p (addnC n k) (Wt q Q hQ g hg)=WC g hg.
  by rewrite eW current_degree_transport_composition eTr.
pose P W := exists (hW : Flat p W) (S0 : C k), Flat k S0 /\ At W hW S0 /\ Act g S0.
exact: (@eq_ind (C p) _ P (ex_intro _ hP (ex_intro _ S hSlice)) _ e).
Qed.

(** Source for [federer_4_3_11_transverse_integral_full]:
    the complete weighted formula of Federer 4.3.11,
    p. 449, with the integer-valued hypothesis on
    the relevant fibre for the integral membership. *)
Theorem federer_4_3_11_transverse_integral_full :
  H k (WB `&` [set x | f x=z])=0%E /\
  exists (hP : Flat p (WC alpha hAlpha0)) (S:C k),
    At (WC alpha hAlpha0) hP S /\ Act alpha S /\ Int k S.
Proof.
have hAlphaS : sp alpha `<=` sp alpha by move=> x hx.
pose hWeighted := @cut_full_weighted alpha hAlpha0 hAlphaS.
split; first exact: hWeighted.1.
case: hWeighted.2=> hP [S hSlice].
exists hP,S; split; first exact: hSlice.2.1.
split; first exact: hSlice.2.2.
have hBT := @normal_current_boundary R h2 N U hU d T hNT.
have [hM hRM] := @cut_full_variation_regular m T hRep hNT.2.
have [hB hRB] := @cut_full_variation_regular d (bd T) hBRep hBT.2.
have hK0 : @compact (XT N) (sp alpha `&` spt m T).
  rewrite setIC; exact: (compact_closedI hNT.2 (@real_function_support_closed R (XT N) alpha)).
have hKB : @compact (XT N) WB.
  rewrite setIC; exact: (compact_closedI hBT.2 (@real_function_support_closed R (XT N) alpha)).
have [cM [hcM hPM]] := @slice_transverse_projected_variation R N n k U A
  (sp alpha `&` spt m T) f D (Gamma m T hRep) hA hf hK0 (fun _ _=>Logic.I)
  (fun x hx=>@hTA x hx.2) (fun x hx=>@hRank x hx.1 hx.2) hM hRM c hc
  (fun x hx=>ltac:(rewrite -eqM; exact: (@hCapM x hx.2))).
have [cB [hcB hPB]] := @slice_transverse_cut_boundary_projection R N n k U f D hf
  (Gamma d (bd T) hBRep) hB hRB I L WB O c hKB (fun _ _=>Logic.I) hBO hCover (@hClosure)
  (@hRankL) (@hLi) hc (fun x hx=>ltac:(rewrite -eqM; exact: (@hCapB x hx))) (ltn0Sn j).
pose rho := Phi (fun _=>1).
have eS := @current_degree_transport_support R h2 N U hU m q eqM T.
have hOff x : ~ (f x=z /\ spt m T x) -> rho x=0.
  rewrite /rho /slice_transverse_fibre_field eS=> hx.
  by case: pselect=> // h; exact: hx h.
have eField (g : X N->R) : Phi g = (fun x=>g x*:rho x).
  apply: funext=> x; rewrite /rho /slice_transverse_fibre_field.
  by case: (pselect (f x = z /\ spt q Q x))=> hF; rewrite ?scale1r ?scaler0.
have hWeight g hg : sp g `<=` sp alpha ->
    exists (hP : Flat p (WC g hg)) (S0 : C k), At (WC g hg) hP S0 /\
    @is_current_density_action R h2 N k (H k) (fun x=>g x*:rho x) S0.
  move=> hgS; pose hGWeighted := @cut_full_weighted g hg hgS.
  have [hpg [Sg hG]] := hGWeighted.2.
  exists hpg,Sg; rewrite -eField; exact: hG.2.
have hAllInteger x : f x=z -> spt m T x -> @real_integers R (alpha x).
  move=> hx hST; case: (pselect (sp alpha x))=> hXa.
  - exact: (@hInteger x hx hXa hST).
  by rewrite (@real_function_zero_off_support R (XT N) alpha x hXa); exists 0%Z.
apply: (@slice_transverse_integral_cut_assembly R h2 N j k K hK T hT f z hl alpha rho hAlpha
  hOff hAllInteger hWeight cM cB hcM hcB hPM hPB S).
by rewrite -eField; exact: hSlice.2.2.
Qed.
End TransverseFullIntegral.
