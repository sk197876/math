(** Federer (1969), 4.3.11, p. 449: one compact chart piece.
    The weighted chart has the actual projection slice and
    the original pointwise multiplicity and orientation.
    The exceptional boundary is measured both in the chart
    and on the chosen fibre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormRegularity NormClassZeroTopology NormOpenDomainLaws NormBoundedLinearTopology NormFiniteLinearBound HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric EuclideanDistributionMeasureContext
  EuclideanSubmanifoldUP TangentConeUP FiniteCoordinates EuclideanBlockCoordinates EuclideanBlockLinearMaps
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue EuclideanDifferentialOrientationContinuity EuclideanFullDomainMeasure
  EuclideanTopScalarCoordinate ExteriorGrading ExteriorMaps FiniteExteriorPowers AlternatingPairing
  CompactSupportFunctionUP SmoothCompactSet SmoothTestSpaces CurrentSpaces CurrentDomain
  CurrentPointEvaluation CurrentSupportGeometry CurrentIntegrationCriterion CurrentMassSealed
  CurrentCoefficientNorms CurrentOrientationSealed CurrentOpenAmbientVariationSealed
  CurrentDensityAction CurrentSummableDensityLocal CurrentContraction CurrentScalarPlateau
  CurrentDegreeTransport SliceTimeDegreeTransport CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CompactSummableMultivectors CompactSummableMultivectorAmbient
  CompactSummableMultivectorDensity CompactSummableFullCurrentAction CurrentLipschitzLebesgueActionDensity
  NormalCurrentsUP IntegralCurrentUnionInclusions FlatCurrentsUP LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  BorelFunctionUP RealMetricBackground
  HausdorffMeasure HausdorffRestrictedLipschitz MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP SummableRealFunctionUP MetricDensities PartialFunctionUP MapSliceDefinition
  SliceTransverseWeightInChart SliceTransverseWeight SliceTransverseChartWeights
  SliceTransverseTopBoundary SliceTransverseCoordinateBoundaryNull SliceTransverseCutoffVariation
  SliceTransverseChartImageCap SliceTransverseCoordinateModel SliceTransverseTopSupport SliceTransverseChartPatch.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CutChart.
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
Local Notation U a := (fun _ : E a=>True).
Local Notation hU a := (fun (x:E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation NC := (fun t:R^o=>`|t|).
Local Notation C a q := (@current_space R h2 a (U a) (hU a) q).
Local Notation Dt a q := (@current_test_space R h2 a (U a) (hU a) q).
Local Notation cv a q := (@current_value R h2 a (U a) (hU a) q).
Local Notation tv a q := (@current_test_value R h2 a (U a) (hU a) q).
Local Notation st a q := (@current_test_support R h2 a q (U a) (hU a)).
Local Notation spt a q := (@current_support R h2 a (U a) (hU a) q).
Local Notation sp a := (@real_function_support R (XT a)).
Local Notation Flat a q := (@is_flat_current R h2 a q (U a) (hU a)).
Local Notation Rep a q := (@is_integration_representable_current R h2 a q (U a) (hU a)).
Local Notation Norm a q := (@is_normal_current R h2 a (U a) (hU a) q).
Local Notation G a q T hT := (@CurrentOpenAmbientVariation.value R h2 a q (U a) (hU a) T hT).
Local Notation Tr a q t e T := (@current_degree_transport R h2 a (U a) (hU a) q t e T).
Local Notation H a q := (@hausdorff_measure R (IT a) q).
Local Notation Leb a := (@euclidean_lebesgue_measure R a).
Local Notation hLeb a := (@euclidean_lebesgue_is_measure R a).
Local Notation p := (@euclidean_first_block_map R n k).
Local Notation j := (@euclidean_last_injection_map R n k).
Local Notation join := (@euclidean_block_join R n k).
Local Notation top a := (e_lambda (@coordinate_basis R a) (ord_tuple a)).
Local Notation Bd a q := (@slice_transverse_boundary_support R h2 a q).
Local Notation inc := (smooth_test_inclusion (@current_smooth_space_laws R h2 N (U N) (hU N) 0%N)).
Local Notation Fwd a b f hf q := (@CurrentFlatLipschitzPushforward.value R h2 a b q (U a) (U b)
  (hU a) (hU b) f (fun _ _=>Logic.I) hf).
Local Notation hFwd a b f hf q T hT := (@CurrentFlatLipschitzPushforward.laws R h2 a b q
  (U a) (U b) (hU a) (hU b) f (fun _ _=>Logic.I) hf T hT).1.
Local Notation Weigh a q T hT alpha ha := (@slice_transverse_weight R h2 a q (U a) (hU a) T hT alpha ha).
Variable (f : E N->E n) (z : E n).
Hypothesis hf : @is_locally_metric_lipschitz R (XT N) (XT n) (U N) f.
Variables (T : C N m) (hT : Rep N m T).
Hypothesis (hTN : Norm N m T) (hPositive : (0<m)%N).
Variable a : E N->R.
Hypothesis ha : norm_class_zero (NX N) NC (U N) a.
Local Notation Wt := (Tr N m d (addnC n k) (Weigh N m T hT a ha)).
Local Notation At S hS := (@is_map_slice_at R h2 N n k (U N) (hU N) f hf Wt hS z S).
Local Notation Ori := (@CurrentOrientation.value R h2 N m (U N) (hU N) T hT).
Local Notation Dim := (@metric_density R (XT N) m (G N m T hT)).
Local Notation pt x := (@euclidean_full_domain_point R N x).
Variables (A O K : set (XT N)) (V : set (XT m)).
Variables (Phi : E N->E m) (Psi : E m->E N) (J : E m->Hom (E m) (E N)).
Hypotheses (hA : @is_euclidean_submanifold R N m 1 A) (hTA : spt N m T `<=` A)
  (hO : open O) (hOK : O `<=` K) (hK : compact K) (hV : open V) (hKV : Phi @` K `<=` V)
  (hLipPhi : @is_metric_lipschitz R (XT N) (XT m) (U N) Phi)
  (hLipPsi : @is_metric_lipschitz R (XT m) (XT N) (U m) Psi)
  (hPhi : norm_class_one (NX N) (NX m) (U N) Phi)
  (hPsi : is_norm_class_one_field (NX m) (NX N) (U m) Psi J)
  (hInv : forall x,A x -> K x -> Psi (Phi x)=x)
  (hPInv : forall u,V u -> K (Psi u) -> Phi (Psi u)=u)
  (hChart : forall u,V u -> [/\ A (Psi u), injective (J u), f (Psi u)=p u &
    norm_tangent_cone (NX N) A (Psi u)=range (J u)])
  (hCa : compact (sp N a)) (hCaO : sp N a `<=` O).
Variable c : R.
Hypotheses (hc : 0<=c)
  (hMass : forall E0,E0 `<=` spt N m T -> (G N m T hT E0<=c%:E*H N m E0)%E).
Local Notation B0 := (Bd N m T `&` [set x | a x!=0]).
Local Notation Bz := (B0 `&` [set x | f x=z]).
Hypotheses (hNull : H N m B0=0%E) (hNullZ : H N k Bz=0%E).

(** Source for [push_degree]: supporting step for the class-one change of
    coordinates for the weighted slice in Federer 4.3.11, p. 449. *)
Local Lemma push_degree l q (e:l=q) (Q:C m l)
    (hL : Flat m l Q) (hQ : Flat m q (Tr m l q e Q)) :
  forall hP hLip,
    Fwd m N Psi hLip q (Tr m l q e Q) hQ =
      Tr N l q e (Fwd m N Psi hLip l Q hP).
Proof.
move: hQ; case: q / e=> hQ hP hLip.
exact: (@current_flat_lipschitz_pushforward_proof_independent R h2 m N l (U m) (U N)
  (hU m) (hU N) Psi (fun _ _=>Logic.I) hLip Q hQ hP).
Qed.

(** Source for [slice_transverse_cut_chart]: the one-chart
    calculation in Federer 4.3.11, p. 449, with the
    original multiplicity and orientation on that chart. *)
Theorem slice_transverse_cut_chart :
  exists (S:C N k) (hS:Flat N d Wt) (theta beta : E m->R) (B : set (XT m)),
    Flat N k S /\ At S hS /\
    is_borel_function (fun u : IT m=>(theta u:real_line_metric R)) /\
    norm_class_zero (NX m) NC (U m) beta /\
    B `<=` Phi @` (Bd N m T `&` K) /\
    (forall x,spt N m T x -> a x!=0 -> beta (Phi x)=a x) /\
    (forall u,beta u!=0 -> V u /\ a (Psi u)!=0 /\ Phi (Psi u)=u) /\
    (forall u,beta u!=0 -> B u -> theta u=0) /\
    (forall u,beta u!=0 -> ~B u ->
      (spt N m T (Psi u) <-> theta u!=0) /\
      (theta u!=0 -> beta u=a (Psi u) /\
        partial_function_graph Dim (Psi u) (`|theta u|)%:E /\
        partial_function_graph Ori (pt (Psi u))
          ((if theta u<0 then -1 else 1)*:euclidean_differential_orientation (J u)))) /\
    forall psi : Dt N k, is_measure_integral (Leb k) (real_total_integrand
      (fun v=>(theta (join (z,v))*beta (join (z,v)))*pairing
        (exterior_power_map (hom_as_linear (hom_comp (J (join (z,v))) j)) k (top k))
        (tv N k psi (Psi (join (z,v)))))) (cv N k S psi)%:E.
Proof.
pose hPhiL := @metric_lipschitz_is_local R (XT N) (XT m) (U N) Phi hLipPhi.
pose hPsiL := @metric_lipschitz_is_local R (XT m) (XT N) (U m) Psi hLipPsi.
have hPhiC := metric_local_lipschitz_continuous_whole hPhiL.
have hKC := continuous_compact (continuous_subspaceT hPhiC) hK.
have [gamma [W [beta [KB [b [hGamma [hW [hAW [hWO [hOne
    [hComp [hBeta [hKBV [hb [hBB [hBOff [hBOn hBW]]]]]]]]]]]]]]]]] :=
  @slice_transverse_chart_weights R h2 N m O K V Phi Psi a hO hV hKC hKV hCa hCaO ha
    (norm_class_one_zero hPsi).
have hWi x : W x -> norm_domain_interior (NX N) W x.
  move=> hx; exact: ((@norm_domain_interior_neighbourhood R (E N) (NX N) (hNX N) W x).2
    (open_nbhs_nbhs (conj hW hx))).
have hVi u : V u -> norm_domain_interior (NX m) V u.
  move=> hu; exact: ((@norm_domain_interior_neighbourhood R (E m) (NX m) (hNX m) V u).2
    (open_nbhs_nbhs (conj hV hu))).
pose X0 := spt N m T `&` st N 0%N gamma.
have hX0K : X0 `<=` K by move=> y hy; exact: (@hOK y (@hGamma y hy.2)).
have hX0Inv y : X0 y -> Psi (Phi y)=y.
  by move=> hy; exact: (@hInv y (@hTA y hy.1) (@hX0K y hy)).
have haOff x : ~W x -> a x=0.
  move=> hx; apply: real_function_zero_off_support=> hs; exact: hx (@hAW x hs).
have hEqB u : (Phi @` X0) u -> beta u=a (Psi u).
  move=> [x hx <-]; apply: hBOn; by exists x; first exact: hX0K.
have [hS [hQ [hR hChartData]]] :=
  @slice_transverse_weight_in_chart R h2 N m Phi Psi hPhiL hPsiL (ex_intro _ J hPsi) T hT gamma hTN
    hX0Inv W hWi hOne a beta ha hBeta haOff hComp hEqB.
have [hSN [hQN [hSS [hQS [eS eR]]]]] := hChartData.
pose T0 := @current_contraction R h2 N 0%N m (U N) (hU N) (inc gamma) T.
pose Q := Fwd N m Phi hPhiL m T0 hS.
pose Qb := Weigh m m Q hQ beta hBeta.
pose QB := Tr m m d (addnC n k) Qb.
have hQF := (@normal_current_is_flat_finite_mass R h2 m m (U m) (hU m) Q hQN).1.
have [hT0 [g [hg hG]]] := @slice_transverse_cutoff_variation R h2 N m (U N) (hU N) T hT gamma.
have hG0 E0 : E0 `<=` spt N m T0 -> (G N m T0 hT0 E0<=(g*c)%:E*H N m E0)%E.
  move=> hSub.
  have hSubT : E0 `<=` spt N m T by move=> y hy; exact: (@hSS y (@hSub y hy)).1.
  have hg0 : (0<=g%:E)%E by rewrite lee_fin; exact: ltW hg.
  have hBound := lee_wpmul2l hg0 (@hMass E0 hSubT).
  rewrite muleA -EFinM in hBound.
  exact: (le_trans (@hG E0) hBound).
have [D hD] := hPhi.
have [L [hL0 hL]] := hLipPhi.
have [M [hM0 hM]] := hLipPsi.
have hL1 : 0<L+1 := ltr_wpDl hL.1 ltr01.
have hLB x y : NX m (Phi x-Phi y)<=(L+1)*NX N (x-y).
  have h := hL.2 x y Logic.I Logic.I.
  rewrite !real_norm_metric_distanceE in h.
  have hNorm : 0<=NX N (x-y) := real_seminorm_nonnegative (hNX N).1 (x-y).
  have hLe : L<=L+1 by rewrite lerDl.
  exact: (le_trans h (@ler_wpM2r R _ hNorm _ _ hLe)).
have hLI : @is_metric_lipschitz_bound R (IT N) (IT m) (U N) Phi L.
  split; first exact: hL.1.
  move=> x y _ _; have h := hL.2 x y Logic.I Logic.I.
  rewrite !real_norm_metric_distanceE in h.
  rewrite !inner_metric_distanceE; exact h.
have hMI : @is_metric_lipschitz_bound R (IT m) (IT N) (U m) Psi M.
  split; first exact: hM.1.
  move=> x y _ _; have h := hM.2 x y Logic.I Logic.I.
  rewrite !real_norm_metric_distanceE in h.
  rewrite !inner_metric_distanceE; exact h.
have [hQ0 [h0 hGQ]] := @slice_transverse_chart_image_cap R h2 N m Phi Psi D hD hPhiL
  (L+1) M (g*c) hL1 hLB hMI (mulr_ge0 (ltW hg) hc) T0 hS hT0
  (@normal_current_is_flat_finite_mass R h2 N m (U N) (hU N) T0 hSN).2
  (fun x hx=>@hX0Inv x (@hSS x hx)) hG0.
have eProof : hQ0=hQ := Prop_irrelevance _ _.
rewrite eProof in hGQ.
pose B := Bd m m Q.
pose E0 := [set u : XT m | B u /\ beta u!=0].
have hBWImg : E0 `<=` Phi @` (B0 `&` W).
  move=> u [hu hb0].
  have [huW huA] := @hBW u hb0.
  have [x [hBd hW0] he] := @slice_transverse_top_boundary_plateau R h2 N m Phi Psi hPhiL
    T gamma hS W hW hOne (fun x hx hxg=>@hX0Inv x (conj hx hxg)) u (conj hu huW).
  have hxT := @slice_transverse_boundary_support_subset R h2 N m T x hBd.
  have e : Psi u=x by rewrite -he (@hInv x (@hTA x hxT) (@hOK x (@hWO x hW0))).
  rewrite e in huA.
  exists x; last exact: he.
  split; last exact: hW0.
  exact: (conj hBd huA).
have hBImg : E0 `<=` Phi @` B0.
  move=> u hu; have [y hy <-] := @hBWImg u hu.
  by exists y; first exact: hy.1.
have hBetaV u : beta u!=0 -> V u.
  move=> hb0; apply: hKBV.
  case: (pselect (smooth_compact_carrier KB u))=> hu; first exact: hu.
  by move: hb0; rewrite (@hBOff u hu) eqxx.
have hE0V : E0 `<=` V by move=> u [_ hb0]; exact: (@hBetaV u hb0).
have hFNull : Leb m E0=0%E.
  have hImg := @hausdorff_lipschitz_on_bound R (IT N) (IT m) (U N) Phi L m B0 hLI (subsetT _).
  rewrite hNull mule0 in hImg.
  have h := le_trans (@measure_mono R (IT m) (H m m) (@hausdorff_measure_is_measure R (IT m) m)
    E0 (Phi @` B0) hBImg) hImg.
  rewrite (euclidean_hausdorff_spherical_lebesgue E0).1 in h.
  by apply/eqP; rewrite eq_le h (measure_nonnegative (hLeb m)).
have hFZ : Leb k [set v | E0 (join (z,v))]=0%E.
  apply: (@slice_transverse_coordinate_boundary_null R N n k z Phi E0 Bz L hLI hNullZ).
  move=> v hv; have [y [hy hyW] e] := @hBWImg _ hv.
  have hY := @hE0V _ hv.
  have hyK : K y := @hOK y (@hWO y hyW).
  have hyT := @slice_transverse_boundary_support_subset R h2 N m T y hy.1.
  have ey : Psi (join (z,v))=y by rewrite -e (@hInv y (@hTA y hyT) hyK).
  have [_ _ h _] := @hChart _ hY.
  have ep : p (join (z,v))=z := congr1 fst (@euclidean_block_joinK R n k (z,v)).
  rewrite ey ep in h.
  exists y; last exact: e.
  exact: (conj hy h).
have [pBound [hP0 hPB]] := @norm_finite_linear_bounded R (E m) (E n) (NX m) (NX n) (hNX m) (hNX n)
  m (@coordinate_basis R m) (@coordinate_basisP R m) p.
have hpL : @is_metric_lipschitz R (XT m) (XT n) (U m) p.
  exists (pBound+1); split; first exact: ltr_wpDl hP0 ltr01.
  split; first exact: addr_ge0 hP0 ler01.
  move=> x y _ _; rewrite !real_norm_metric_distanceE -(linB (hom_linear p)).
  have hNorm : 0<=NX m (x-y) := real_seminorm_nonnegative (hNX m).1 (x-y).
  have hLe : pBound<=pBound+1 by rewrite lerDl.
  exact: (le_trans (hPB (x-y)) (@ler_wpM2r R _ hNorm _ _ hLe)).
pose hp := @metric_lipschitz_is_local R (XT m) (XT n) (U m) p hpL.
have hAgree u : V u -> p u=f (Psi u).
  by move=> hu; have [_ _ h _] := @hChart u hu; exact: esym h.
have [xi [theta [hQB [S [eQ [hTheta [hCoeff [hVan [hConst [hSF [hAt hAct]]]]]]]]]]] :=
  @slice_transverse_coordinate_model R h2 N n k V KB hVi hKBV f Psi J hf hp hpL hLipPsi hPsi hAgree
    Q hQ B ((L+1)^+m*(g*c)*M^+m) b beta z hBeta hPositive hQF
    (@slice_transverse_boundary_support_closed R h2 m m Q) (@slice_transverse_top_boundary_carried R h2 m Q)
    h0 (ltW hb) hGQ hBB hBOff hFNull hFZ.
have ePush := @push_degree m d (addnC n k) Qb hR hQB hR hPsiL.
rewrite eR in ePush.
pose P := Fwd m N Psi hPsiL d QB hQB.
pose hPS := hFwd m N Psi hPsiL d QB hQB.
pose hAtPred (Z:C N d) := exists hZ : Flat N d Z,
  @is_map_slice_at R h2 N n k (U N) (hU N) f hf Z hZ z S.
have hAP : hAtPred P by exists hPS.
have [hWt hAS] := eq_ind P hAtPred hAP Wt ePush.
have hCut y : V y -> W (Psi y) -> K (Psi y).
  move=> _ hy; exact: (@hOK _ (@hWO _ hy)).
have hBetaP u : beta u!=0 -> V u /\ a (Psi u)!=0 /\ Phi (Psi u)=u.
  move=> hb0.
  have hu := @hBetaV u hb0.
  have [hw ha0] := @hBW u hb0.
  by split=> //; split=> //; exact: (@hPInv u hu (@hCut u hu hw)).
exists S,hWt,theta,beta,E0.
split; first exact: hSF.
split; first exact: hAS.
split; first exact: hTheta.
split; first exact: hBeta.
split.
- move=> u hu; have [y [hy hyW] he] := @hBWImg u hu.
  exists y; last exact: he.
  exact: (conj hy.1 (@hOK y (@hWO y hyW))).
split.
- move=> x hx hax.
  have hxa : sp N a x.
    apply: (@subset_closure (XT N) [set y : XT N | a y<>0] x)=> e.
    by rewrite e eqxx in hax.
  have hxK := @hOK x (@hCaO x hxa).
  have hPhiK : (Phi @` K) (Phi x) by exists x.
  by rewrite (@hBOn _ hPhiK) (@hInv x (@hTA x hx) hxK).
split; first exact: hBetaP.
split; first by move=> u _ hu; exact: hVan u hu.1.
split; last exact: hAct.
move=> u hb0 hu0.
have [huV [hua huP]] := @hBetaP u hb0.
have huB : ~B u by move=> hBu; exact: hu0 (conj hBu hb0).
have [huW _] := @hBW u hb0.
have [O0 [hO0 [huO0 [hO0B hC0]]]] := @hConst u huB.
have hCI : @compact (IT m) (Phi @` K).
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hKC.
  by rewrite image_id in h.
have hOff : measure_almost_everywhere_on (Leb m) (~` (Phi @` K))
    [set x | @euclidean_top_scalar_coordinate R h2 m (@compact_summable_multivector_ambient_value R h2 m m (U m) (hU m) xi x)=0].
  have hXi := @compact_summable_multivector_current_representable R h2 m m (U m) (hU m) xi.
  have hMeas := @compact_summable_multivector_ambient_measurable R h2 m m (U m) (hU m) xi.
  have hI := @compact_summable_multivector_ambient_integral R h2 m m (U m) (hU m) xi.
  have hF := @current_summable_density_locally_integrable R h2 m m (Leb m) (hLeb m)
    (@euclidean_distribution_measure_open R m) _ _ hMeas hI.
  have hSpt := @current_lipschitz_lebesgue_action_density_compact R h2 m m (U m) (hU m) xi.
  have hXiK : spt m m (@compact_summable_multivector_current R h2 m m (U m) (hU m) xi)
      `<=` Phi @` K.
    move=> x hx; rewrite -eQ in hx.
    have [y hy e] := @hQS x hx.
    exists y; first exact: (@hX0K y hy).
    exact: e.
  have hRaw0 := @slice_transverse_top_support R h2 m m _ _ hXi hF
    (@compact_summable_full_current_action R h2 m m xi) hSpt
    (ex_intro _ (@compact_summable_multivector_size R h2 m m (U m) (hU m) xi) hI) (Phi @` K)
    (compact_closed (@metric_hausdorff R (XT m)) hKC) hXiK.
  apply: (measure_almost_everywhere_on_implication (Leb m) _ _).2.
  apply: (@measure_almost_everywhere_mono R (E m) (Leb m) (hLeb m) _ _ _
    ((measure_almost_everywhere_on_implication (Leb m) _ _).1 hRaw0))=> y hy hY.
  change (@euclidean_top_scalar_coordinate R h2 m
    (@compact_summable_multivector_ambient_value R h2 m m (U m) (hU m) xi y)=0).
  by rewrite (hy hY) linear0.
have hLocal : measure_almost_everywhere_on (Leb m) O0
    [set x | @euclidean_top_scalar_coordinate R h2 m (@compact_summable_multivector_ambient_value R h2 m m (U m) (hU m) xi x)=theta u].
  apply: (measure_almost_everywhere_on_implication (Leb m) _ _).2.
  apply: (@measure_almost_everywhere_mono R (E m) (Leb m) (hLeb m) _ _ _
    ((measure_almost_everywhere_on_implication (Leb m) _ _).1 hCoeff))=> y hy hY.
  change (@euclidean_top_scalar_coordinate R h2 m
    (@compact_summable_multivector_ambient_value R h2 m m (U m) (hU m) xi y)=theta u).
  by rewrite (hy (@hO0B y hY)) (@hC0 y hY).
have hPlateau (psi : Dt N m) : st N m psi `<=` W ->
    cv N m (Fwd m N Psi hPsiL m (@compact_summable_multivector_current R h2 m m (U m) (hU m) xi)
      (@current_lipschitz_lebesgue_action_density_flat R h2 m m (U m) (hU m) xi)) psi=cv N m T psi.
  move=> hSt.
  have ePush0 := @current_flat_lipschitz_pushforward_congruence R h2 m N m (U m) (U N) (hU m) (hU N)
    Psi (fun _ _=>Logic.I) hPsiL _ Q (@current_lipschitz_lebesgue_action_density_flat R h2 m m (U m) (hU m) xi)
    (hFwd N m Phi hPhiL m T0 hS) (esym eQ).
  rewrite ePush0 eS /T0 current_contraction_evaluation.
  by rewrite (@current_scalar_test_local_plateau R h2 N m (U N) (hU N) W (inc gamma) hOne psi hSt).
have hInto u0 : V u0 -> W (Psi u0) ->
    [/\ A (Psi u0), Phi (Psi u0)=u0, injective (J u0) &
      norm_tangent_cone (NX N) A (Psi u0)=range (J u0)].
  move=> hv0 hW0; have [ha0 hi0 _ hR0] := @hChart u0 hv0.
  by split=> //; exact: (@hPInv u0 hv0 (@hCut u0 hv0 hW0)).
have hOut x : A x -> W x -> (Phi @` K) (Phi x) /\ Psi (Phi x)=x.
  move=> hx hw; have h := @hOK x (@hWO x hw).
  by split; [exists x|exact: (@hInv x hx h)].
have [hSupp hLocal0] := @slice_transverse_chart_patch R h2 N m hPositive T hT A W V (Phi @` K)
  hA hW hV hCI hKV Phi Psi J (norm_class_one_zero hD) hPsi hLipPsi (ex_intro _ M (conj hM0 hMI))
  hInto hOut xi hOff hPlateau O0 u (theta u) hO0 huO0 huV huW hLocal.
split; first exact: hSupp.
move=> hTh; split; last exact: hLocal0 hTh.
have huK : K (Psi u) := @hCut u huV huW.
have hPhiK : (Phi @` K) u.
  exists (Psi u); first exact: huK.
  exact: huP.
exact: @hBOn u hPhiK.
Qed.
End CutChart.
