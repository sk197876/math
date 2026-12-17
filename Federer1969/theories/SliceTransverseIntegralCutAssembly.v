(** Federer (1969), 4.3.11, p. 449. Integer values
    of the multiplier on the fibre yield an integral
    weighted slice. The finite signed sum uses the
    integral group of 4.1.24, p. 381. *)
From mathcomp Require Import all_boot all_order all_algebra ssrint finmap
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormClassOneUP
  NormRegularity NormClassZeroTopology NormClassOneCompactLipschitz ScalarNormExtendedEmbedding
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric ExteriorGrading
  CurrentSpaces CurrentDomain CurrentBoundary CurrentIntegrationCriterion CurrentMeasurableRestriction CurrentSlicesUP
  CurrentOpenAmbientVariationSealed CurrentDegreeTransport CurrentDensityAction CurrentDensityArithmetic
  CurrentRectifiableSourceUP NormalCurrentsUP IntegralCurrentClassesUP IntegralCurrentAlgebra
  IntegralCurrentInclusions IntegralCurrentUnionInclusions IntegralCurrentMonotone RectifiableIntegerScale VitaliNonmeasurableSet
  SmoothCompactSet RealMetricBackground CompactSupportFunctionUP
  LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity LipschitzConstantConstruction LipschitzNeighbourhoodRetractUP
  OpenLocalLipschitzCompact McShaneExtensionTheorem
  LebesgueScalarMeasure EuclideanLebesgueDimensions HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  MapSliceDefinition MapSliceContinuity FlatCurrentsUP SliceTimeDegreeTransport
  SliceTransverseRegularCut SliceTransverseLocalIntegral SliceTransverseWeight
  SliceTransverseIntegralCutIntervals SliceTransverseIntegralCutBoundary SliceTransverseIntegralCutPlateau
  SliceTransverseIntegralCutVariation SliceTransverseIntegralCutAgreement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutAssembly.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N j k : nat.
Local Notation n := (j.+1).
Local Notation d := (k+j)%N.
Local Notation m := (d.+1).
Local Notation p := (k+n)%N.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation LR := (real_line_metric R).
Local Notation U := (fun _ : X=>True).
Local Notation hU := (fun x : X=>fun _ : True=>@norm_full_domain_interior R X (NX N) x).
Local Notation UT := (current_domain R N U).
Local Notation C a := (@current_space R h2 N U hU a).
Local Notation Rep a := (@is_integration_representable_current R h2 N a U hU).
Local Notation spt a := (@current_support R h2 N U hU a).
Local Notation IC a := (@is_integral_current R h2 N U hU a).
Local Notation J a := (@is_integral_current_supported_in R h2 N U hU a).
Local Notation F a := (@is_flat_current R h2 N a U hU).
Local Notation bd := (@current_boundary R h2 N d U hU).
Local Notation NC := (fun t:R^o=>`|t|).
Local Notation sp := (@real_function_support R (XT N)).
Local Notation Tr := (@current_degree_transport R h2 N U hU m p (esym (addnS k j))).
Local Notation H := (@hausdorff_measure R (IT N) k).
Local Notation hH := (@hausdorff_measure_is_measure R (IT N) k).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation avar a P hP := (@CurrentOpenAmbientVariation.value R h2 N a U hU P hP).
Variable K : smooth_compact_set (hNX N) U.
Hypothesis hK : @is_metric_lipschitz_neighbourhood_retract R (XT N) U (smooth_compact_carrier K).
Variable (T : C m) (hT : J m K T).
Let hNT := (@integral_current_normal_supported R h2 N U hU K m T hT).1.
Local Notation hRep := hNT.1.1.
Local Notation hBRep := hNT.1.2.
Variable (f : X->Y) (z : XT n).
Hypothesis hf : @is_locally_metric_lipschitz R (XT N) (XT n) U f.
Variable (alpha : X->R) (rho : X->exterior_power X k).
Hypotheses (hAlpha : norm_class_one (NX N) NC U alpha)
  (hRho : forall x, ~ (f x=z /\ spt m T x) -> rho x=0)
  (hInteger : forall x, f x=z -> spt m T x -> @real_integers R (alpha x)).
Local Notation Wt a ha := (@slice_transverse_weight R h2 N m U hU T hRep a ha).
Local Notation At Q hQ S := (@is_map_slice_at R h2 N n k U hU f hf Q hQ z S).
Local Notation Act a := (@is_current_density_action R h2 N k H (fun x=>a x*:rho x)).
Hypothesis hWeight : forall (a : X->R) (ha : norm_class_zero (NX N) NC U a),
  sp a `<=` sp alpha -> exists (hP : F p (Tr (Wt a ha))) (S : C k),
    At (Tr (Wt a ha)) hP S /\ Act a S.
Variables cM cB : R.
Hypotheses (hcM : 0<=cM) (hcB : 0<=cB)
  (hProjM : forall B : set (XT n), measure_measurable Leb B -> (Leb B< +oo)%E ->
    (avar m T hRep ((f @^-1` B) `&` (sp alpha `&` spt m T))<=cM%:E*Leb B)%E)
  (hProjB : forall B : set (XT n), measure_measurable Leb B -> (Leb B< +oo)%E ->
    (avar d (bd T) hBRep ((f @^-1` B) `&` (sp alpha `&` spt d (bd T)))<=cB%:E*Leb B)%E).

(** Source for [cut_integral_scale]: supporting step for the additive integral
    current class of Federer 4.1.24, pp. 381–382, for the integer-weight
    conclusion of 4.3.11, p. 449. *)
Local Lemma cut_integral_scale (c : R) a (Q : C a) : @real_integers R c -> IC a Q -> IC a (c*:Q).
Proof.
move=> hc [L hQ]; exists L.
case: a Q hQ=> [|a] Q hQ; first exact: (@rectifiable_current_integer_scale R h2 N 0 U hU L Q c hc hQ).
split; first exact: (@rectifiable_current_integer_scale R h2 N a.+1 U hU L Q c hc hQ.1).
rewrite (linZ (hom_linear (@current_boundary R h2 N a U hU))).
exact: (@rectifiable_current_integer_scale R h2 N a U hU L _ c hc hQ.2).
Qed.

(** Source for [cut_integral_add]: supporting step for the additive integral
    current class of Federer 4.1.24, pp. 381–382, for the integer-weight
    conclusion of 4.3.11, p. 449. *)
Local Lemma cut_integral_add a (Q P : C a) : IC a Q -> IC a P -> IC a (Q+P).
Proof.
move=> [KQ hQ] [KP hP].
pose L := @smooth_compact_union R X (NX N) (hNX N) U KQ KP.
exists L; apply: integral_current_add_supported.
- exact: (@integral_current_compact_monotone R h2 N U hU KQ L (fun x hx=>or_introl hx) a Q hQ).
exact: (@integral_current_compact_monotone R h2 N U hU KP L (fun x hx=>or_intror hx) a P hP).
Qed.

(** Source for [slice_transverse_integral_cut_assembly]:
    the integral membership in Federer 4.3.11, p. 449,
    under integer values on the original fibre. The
    support disjointness uses 4.3.1, p. 437. *)
Theorem slice_transverse_integral_cut_assembly (S0 : C k) : Act alpha S0 -> IC k S0.
Proof.
move=> hS0.
pose A := sp alpha.
pose S := [set x : XT N | f x=z /\ spt m T x].
have hfc := metric_local_lipschitz_continuous_whole hf.
have hS : @compact (XT N) S.
  change (@compact (XT N) ((f @^-1` [set z]) `&` spt m T)).
  rewrite setIC; apply: (compact_closedI hNT.2).
  exact: ((@continuous_closedP (XT N) (XT n) f).1 hfc [set z]
    (compact_closed (@metric_hausdorff R (XT n)) (@compact_set1 (XT n) z))).
have [D hD] := hAlpha.
have hAlphaC : continuous (fun x : XT N => (alpha x : LR)).
  move=> x.
  refine (@continuous_comp [the topologicalType of XT N]
    [the topologicalType of real_norm_metric_space (@scalar_absolute_value_norm R)] [the topologicalType of LR]
    (fun y=>alpha y) (fun t=>t) x _ _).
  - exact: (@norm_class_zero_continuous_at R X R^o (NX N) NC (hNX N)
      (@scalar_absolute_value_norm R) U alpha x (norm_class_one_zero hD) Logic.I).
  exact: (@scalar_norm_real_identity_continuous R (alpha x)).
have [L [hL0 hL]] := @norm_class_one_compact_lipschitz R X R^o (NX N) NC (hNX N)
  (@scalar_absolute_value_norm R) U (smooth_compact_carrier K) alpha hAlpha
  (fun _ _=>Logic.I) (smooth_compact_is_compact K).
have hAlphaL : @is_metric_lipschitz R (XT N) LR (smooth_compact_carrier K) alpha.
  exists L; split; first exact hL0.
  split; first exact hL.1.
  move=> x y hx hy; have h := hL.2 x y hx hy.
  rewrite real_norm_metric_distanceE in h.
  by rewrite real_line_metric_distanceE.
have [u [hU0 [hUeq _]]] := @federer_2_10_44_scalar R (XT N) (smooth_compact_carrier K) alpha hAlphaL.
pose hu := metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hU0).
have hUS x : spt m T x -> u x=alpha x.
  move=> hx; exact: (@hUeq x ((@integral_current_normal_supported R h2 N U hU K m T hT).2 x hx)).
have hFK := @norm_open_local_lipschitz_compact R X Y (NX N) (NX n) (hNX N) (hNX n)
  U f (smooth_compact_carrier K) hU hf (smooth_compact_is_compact K) (fun _ _=>Logic.I).
have [M hM] := @least_metric_lipschitz_constant_exists R (XT N) (XT n) (smooth_compact_carrier K) f hFK.
pose Lo t := @current_slice_closed_sublevel R N U u t.
pose LoT t := @current_measurable_restriction R h2 N m U hU T hRep (Lo t)
  (@current_slice_closed_sublevel_measurable R h2 N U hU u hu m T hRep t).
pose Good := [set t : LR | J m K (LoT t)].
have hGood : measure_almost_everywhere (@lebesgue_scalar_measure R) Good.
  exact: (@slice_transverse_regular_cut R h2 N d K hK u hU0 T hT).1.
have hIZ x : S x -> @real_integers R (alpha x) by move=> [hx hxT]; exact: (@hInteger x hx hxT).
have [I [a [b [hBands hCover]]]] := @slice_transverse_choose_integer_bands R (XT N) S alpha hS
  hAlphaC hIZ Good hGood.
pose ci (i : I) : R := (val i)%:~R.
have hPiece i : exists (theta : X->R) (Q : C k), IC k Q /\ Act theta Q /\
  forall x, S x -> theta x=(if alpha x == ci i then 1 else 0).
  have [hi [ha0 [ha [hb [hb0 [hGa hGb]]]]]] := hBands i.
  have hab := ltW (lt_trans ha hb).
  pose Bt := @slice_transverse_band_cut R h2 N u hu m T hRep (a i) (b i).
  pose hBt := @slice_transverse_band_cut_integral R h2 N u hu d K T hT (a i) (b i) hab hGa hGb.
  have hClosed x : S x -> a i<=alpha x -> alpha x<=b i -> alpha x=ci i.
    move=> hx hl hr; have [l eL] := @hIZ x hx.
    have hInBand : a i<=(l%:~R : R) /\ l%:~R<=b i by rewrite -eL.
    have eI := (@slice_transverse_integer_band_at R (val i) l (a i) (b i) ha0 ha hb hb0).1 hInBand.
    by rewrite eL -eI.
  have hAway x : spt m T x -> f x=z -> u x<>a i /\ u x<>b i.
    move=> hx hxz; rewrite (@hUS x hx).
    split=> eX.
    - have hEq := @hClosed x (conj hxz hx) (ltac:(by rewrite eX)) (ltac:(by rewrite eX)).
      have eAi : a i=(val i)%:~R := etrans (esym eX) hEq.
      by rewrite eAi ltxx in ha.
    have hEq := @hClosed x (conj hxz hx) (ltac:(by rewrite eX)) (ltac:(by rewrite eX)).
    have eBi : b i=(val i)%:~R := etrans (esym eX) hEq.
    by rewrite eBi ltxx in hb.
  have hNonzero x : a i<=alpha x -> alpha x<=b i -> alpha x<>0.
    move=> hl hr e0.
    have h0 : a i<=((0%Z)%:~R : R) /\ (0%Z)%:~R<=b i by rewrite !mulr0z -e0.
    have eI := (@slice_transverse_integer_band_at R (val i) 0%Z (a i) (b i) ha0 ha hb hb0).1 h0.
    by move: hi; rewrite eI eqxx.
  have hOn x : spt m T (set_val x) -> (Lo (b i) `\` Lo (a i)) x -> A (set_val x).
    move=> hx [hHi hLo]; apply: (@subset_closure (XT N)).
    have hlt : a i<u (set_val x) by rewrite ltNge; exact/negP.
    apply: hNonzero; rewrite -(@hUS (set_val x) hx); [exact: ltW hlt|exact: hHi].
  have [V [hV [hzV hCap]]] := @slice_transverse_band_cut_variation R h2 N n d u f hu hfc (a i) (b i)
    A K T hT hBt z cM cB hab hOn hAway hProjM hProjB.
  have [hAtZ [K' [_ hIZ']]] := @slice_transverse_local_integral R h2 N j K hK f hf M hM k Bt hBt
    V (cM+cB) hV (addr_ge0 hcM hcB) hCap z hzV.
  have [theta [W [hTheta [hCT [hST [hW [hSW hSel]]]]]]] := @slice_transverse_band_plateau R N S alpha
    hS hAlphaC hIZ (val i) (a i) (b i) ha0 ha hb hb0.
  have hTheta0 := (@norm_class_zeroP R X R^o (NX N) NC (hNX N) (@scalar_absolute_value_norm R)
    U theta).1 (hTheta 0%N).
  have hTS : sp theta `<=` A.
    move=> x hx; have [hLo hXi] := @hST x hx.
    exact: (@subset_closure (XT N) _ _ (@hNonzero x (ltW hLo) (ltW hXi))).
  have [hWeightFlat [Q [hQ hAQ]]] := @hWeight theta hTheta0 hTS.
  have hSel' x : W x -> spt m T x -> theta x=(if (a i<u x) && (u x<=b i) then 1 else 0).
    by move=> hx hTx; rewrite (@hUS x hTx); exact: hSel.
  have eQ := @slice_transverse_band_slice_agreement R h2 N m T hRep u theta (a i) (b i) W hu
    hTheta0 hW hSel' n k (esym (addnS k j)) f hf z hWeightFlat _ Q _
    (fun x hx hT0=>@hSW x (conj hx hT0)) hQ hAtZ.
  exists theta,Q; split.
  - rewrite eQ; by exists K'.
  split; first exact hAQ.
  move=> x hx; rewrite (@hSel x (@hSW x hx)); case: eqP=> hEq.
  - by rewrite hEq ha (ltW hb).
  case hIn : ((a i<alpha x) && (alpha x<=b i))=> //.
  have /andP [hl hr] := hIn.
  by exfalso; exact: (hEq (@hClosed x hx (ltW hl) hr)).
have [theta hTheta] := choice hPiece.
have [Q hQ] := choice hTheta.
pose Z := \sum_(i : I) ci i*:Q i.
have hIZ0 : IC k Z.
  rewrite /Z; apply: (big_ind (IC k)).
  - exists K; exact: (@integral_current_zero_supported R h2 N U hU K k).
  - exact: cut_integral_add.
  move=> i _; apply: (@cut_integral_scale (ci i) k _ _ (hQ i).1).
  by exists (val i).
have hScaled i : @is_current_density_action R h2 N k H (fun x=>ci i *: (theta i x*:rho x)) (ci i*:Q i).
  exact: (@current_density_scaled_action R h2 N k H hH _ _ (ci i) (hQ i).2.1).
have hSum := @current_density_finite_sum_action R h2 N k H hH [the finType of (I : Type)]
  (fun i x=>ci i *: (theta i x*:rho x)) (fun i=>ci i*:Q i) hScaled.
have eA x : S x -> (\sum_(i : I) ci i * theta i x)=alpha x.
  move=> hx.
  case: (eqVneq (alpha x) 0)=> [e0|hNe].
  - rewrite e0; apply: big1=> i _.
    have hNei : ci i !=0 by rewrite /ci intr_eq0; exact: (hBands i).1.
    by rewrite ((hQ i).2.2 x hx) e0 eq_sym (negPf hNei) mulr0.
  have [i eI] := @hCover x hx hNe.
  rewrite (bigD1 i) //= ((hQ i).2.2 x hx) eI eqxx mulr1.
  suff -> : (\sum_(l : I | l != i) ci l*theta l x)=0 by rewrite addr0.
  apply: big1=> l hl.
  have hNei : ci i!=ci l.
    apply/eqP=> hEq; have eVal : val i=val l := intr_inj hEq.
    have eLI : l = i := val_inj (esym eVal).
    by move: hl; rewrite eLI eqxx.
  by rewrite ((hQ l).2.2 x hx) eI (negPf hNei) mulr0.
have eRho x : (\sum_(i : I) ci i *: (theta i x*:rho x))=alpha x*:rho x.
  case: (pselect (S x))=> hx.
  - rewrite -(@eA x hx) scaler_suml.
    by apply: eq_bigr=> i _; rewrite scalerA.
  rewrite (@hRho x hx) scaler0.
  by apply: big1=> i _; rewrite !scaler0.
have hZ : Act alpha Z.
  move=> psi; apply: (measure_integral_graph_equivalent _ (hSum psi))=> x t.
  by rewrite !real_total_integrand_graph eRho.
have eS := @current_rectifiable_source_unique R h2 N k U hU (fun x=>alpha x*:rho x) S0 Z hS0 hZ.
by rewrite eS.
Qed.
End CutAssembly.
