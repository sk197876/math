(** Federer (1969), 4.2.13--14, pp. 410--411, modulo nu in
    4.2.26, p. 431. Rotate at each scale and use a common good
    translation for the paired ordinary approximation. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentDomain
  CurrentSpaces CurrentBoundary CurrentMassBasic CurrentMassSealed
  SmoothCompactSet
  CurrentSupportGeometry FlatCurrentFinite IntegralCurrentClassesUP
  IntegralCurrentInclusions RectifiableCurrentBasic
  BoundaryRectifiabilityLocalReplacement IntegralClosureBall
  CurrentBoundarySupport HausdorffMeasure
  IntegralGeometricMeasure IntegralGeometricDeformationMap
  IntegralGeometricDeformationRotation DeformationTheoremTranslation
  CubicalRetraction CubicalRetractionSymmetry AdmissibleDeformationUP
  AdmissibleDeformationPushforwardValue
  FlatChainsModNuSplit FlatChainsModNuMass FlatChainsModNuMassApprox
  FlatChainsModNuSize FlatChainsModNuBoundaryApprox FlatChainsModNuCongruence
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward RadonMeasureUP
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureAlmostUP NonnegativeSum
  ExtendedRealOrderLimit NuDeformationTranslation
  NuDeformationTranslationIntegral
  NuDeformationTranslationVariation NuDeformationWeightedConvergenceCurrent
  NuDeformationWeightedConvergenceApprox NuDeformationApproximationSupportPair
  NuDeformationApproximationSupportSequence
  NuDeformationPairedTranslationAdjustment
  NuDeformationPairedTranslationAdmissible
  NuDeformationIntegralGeometricEstimate
  NuDeformationIntegralGeometricCommonCarrier
  NuDeformationIntegralGeometricOrdinaryEvent
  NuDeformationIntegralGeometricPairedLimit
  NuDeformationIntegralGeometricTranslation
  NuDeformationIntegralGeometricProjectionEventual
  NuDeformationIntegralGeometricUpperLimit
  NuDeformationIntegralGeometricScaleApply
  NuDeformationIntegralGeometricConstants.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricScaled.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation hNX := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ET := (inner_metric_space ip).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation Ma p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation Fnu J p := (@nu_flat_size R h2 n Full hFull J nu p).
Local Notation varNu p := (@nu_variation R h2 n Full hFull nu p).
Local Notation var p := (@nu_deformation_variation R h2 n nu p).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation gifIn J p :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull p J).
Local Notation intIn J p :=
  (@is_integral_current_supported_in R h2 n Full hFull p J).
Local Notation Int J := (norm_domain_interior NX (smooth_compact_carrier J)).
Local Notation Ball r := (@closed_ball_index R n (0 : X) r).
Local Notation q := (@nu_deformation_approximation_error R).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation upper := (@nu_deformation_geometric_eventual_upper R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation bin p := ((3 * 'C(n,(p%N)))%:R : R).
Local Notation scale p := ((n%:R ^+ p%N)%R : R).
Local Notation A p := (scale p * bin p) (p in scope nat_scope).
Local Notation hScale := (2 * Num.sqrt n%:R : R).
Local Notation B j := (hScale * (A j.+1 + A j)).

(** Source for [nu_deformation_integral_geometric_scaled]:
    the 4.2.13 exterior estimate of Federer, p. 410, with the
    ordinary integral approximations and modular masses of 4.2.26,
    pp. 429 and 431. The compact index is independent of scale. *)
Theorem nu_deformation_integral_geometric_scaled j :
  @nu_deformation_integral_geometric_scaled_claim R h2 n nu j.
Proof.
move=> hmn D K hNu hK hK0.
have hm := ltnW hmn.
have [r [c [hr [hDR [hRJ [hCJ hMap]]]]]] :=
  @nu_deformation_integral_geometric_common_carrier R n D.
pose J := Ball (c + 1).
pose E := Ball r.
have hDJ : smooth_compact_carrier D `<=` Int J.
  move=> x hx; apply: hRJ.
  exact: (@norm_domain_interior_member R X NX hNX _ x (@hDR x hx)).
have hA p : 0 <= A p by rewrite mulr_ge0 ?exprn_ge0 ?ler0n.
have hScale0 : 0 <= hScale by rewrite mulr_ge0 ?sqrtr_ge0 // ler0n.
have hCoefTop : 0 <= 1 + A j.+1 by rewrite addr_ge0 ?ler01.
have hCoefBd : 0 <= B j by rewrite mulr_ge0 ?addr_ge0.
exists J, (1 + A j.+1), (B j); split=> //; split=> //; split=> //.
move=> S hS0 hMS hMB eps heps heps1.
have hS : gif j.+1 S by exists D.
have hBD : gif j (bd j S) := nu_global_boundary_integral_flat hS.
have hSD := flat_current_supported_support
  (integral_flat_current_is_flat_supported hS0).
have hSE : spt j.+1 S `<=` Int E := fun x hx => @hDR x (@hSD x hx).
have [hmS [hrS eS]] := nu_deformation_variation_laws hS hMS.
have [hmB [hrB eB]] := nu_deformation_variation_laws hBD hMB.
have hTau : (var j.+1 S setT < +oo)%E by rewrite eS.
have hGamma : (var j (bd j S) setT < +oo)%E by rewrite eB.
have hV0 : (0 <= var j.+1 S (~` K))%E := measure_nonnegative hmS _.
have hM0 : (0 <= Mnu j.+1 S)%E := nu_mass_ge0 _ _.
have hB0 : (0 <= Mnu j (bd j S))%E := nu_mass_ge0 _ _.
have hExt : var j.+1 S (~` K) = varNu j.+1 S [set z : UT | ~ K (set_val z)].
  by [].
case: (pselect (K !=set0))=> hKe; last first.
  have eK : K = set0.
    by apply/seteqP; split=> // x hx; exfalso; apply: hKe; exists x.
  have hF := @federer_4_2_26_mass_flat_le R h2 n Full hFull nu J j.+1 S
    hS (fun x hx => hDJ x (hSD x hx)).
  rewrite -hExt eK setC0 eS.
  apply: le_trans hF _.
  have hCoeff : (1%:E <= (1 + A j.+1)%:E)%E by rewrite lee_fin lerDl.
  have hLead := @lee_wpmul2r R (Mnu j.+1 S) hM0 _ _ hCoeff.
  rewrite mul1e in hLead.
  have hCoeffBd : (0 <= (eps * B j)%:E)%E.
    by rewrite lee_fin; exact: mulr_ge0 (ltW heps) hCoefBd.
  have hRest := mule_ge0 hCoeffBd (adde_ge0 hM0 hB0).
  by have := leeD hLead hRest; rewrite adde0.
have [g [gi [hg hgi hgK hgiK hN]]] :=
  integral_geometric_rotation_choice eps (ltn0Sn j) hK hK0.
pose Phi (x : ET) : ET := integral_geometric_chart g eps x.
pose img (mu : set ET -> \bar R) := measure_pushforward Phi mu.
have hClosed : @closed ET K.
  have hC := @continuous_compact XT ET (fun x => x) K
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n)) hK.
  rewrite image_id in hC.
  exact: (compact_closed (@metric_hausdorff R ET) hC).
have hRet := @integral_closure_ball_retract R n 0 r hr.
have [Rs [Qs [hR [hQ [hCross _]]]]] :=
  @nu_deformation_paired_support_approximating_sequences R h2 n Full hFull
    nu E hRet j S hS hSE.
have [As [Bs [Cs hAdjust]]] :=
  @nu_deformation_choose_paired_boundary_adjustments R h2 n Full hFull
   E nu j Rs Qs hR.1.1 hQ.1.1 hCross.
have hAs i : intIn E j (As i) by have [h _ _ _ _] := hAdjust i.
have hBs i : intIn E j.+1 (Bs i) by have [_ h _ _ _] := hAdjust i.
have hCs i : intIn E j (Cs i) by have [_ _ h _ _] := hAdjust i.
have hRB i : intIn E j.+1 (Rs i - Bs i) by have [_ _ _ h _] := hAdjust i.
have hMassError i : (Ma j (As i) + Ma j.+1 (Bs i) <= (q i + q i + q i)%:E)%E.
  by have [_ _ _ _ [_ h]] := hAdjust i.
have eBd i : bd j (Rs i - Bs i) = Qs i + As i + Cs i *+ nu.
  by have [_ _ _ _ [h _]] := hAdjust i.
have hPair := @nu_deformation_integral_geometric_paired_almost R h2 n nu
  g gi hg hgi hgK hgiK eps heps E j S hS hSE Rs Qs hR.1 hQ.1 hm hMS hMB.
have hOrd := @nu_deformation_integral_geometric_ordinary_event R h2 n
  g gi hg hgi hgK hgiK eps heps E j Rs Bs Qs As Cs hm
  hR.1.1 hBs hRB hQ.1.1 hAs hCs.
have [hSumA hSumB] := @nu_deformation_boundary_adjustment_masses_summable
  R h2 n Full hFull j As Bs hMassError.
pose vol p (P : C p) hp := @nu_deformation_integral_variation R h2 n E p P hp.
pose errors k i := if k == 0%N then vol j (As i) (hAs i)
  else vol j.+1 (Bs i) (hBs i).
pose degree k := if k == 0%N then j else j.+1.
have hVol p P hp := @nu_deformation_integral_variation_laws R h2 n E p P hp.
have hErrors : @nu_deformation_error_series R n degree errors.
  move=> k; rewrite /degree /errors; case: ifP=> _; split.
  - exact: leq_trans (leqnSn _) hm.
  - split.
      by move=> i; have [hg0 hgR _ _] := hVol j (As i) (hAs i).
    suff e : (fun i => vol j (As i) (hAs i) setT) = (fun i => Ma j (As i)).
      by rewrite e.
    by apply: funext=> i; have [_ _ h _] := hVol j (As i) (hAs i).
  - exact: hm.
  split.
    by move=> i; have [hg0 hgR _ _] := hVol j.+1 (Bs i) (hBs i).
  suff e : (fun i => vol j.+1 (Bs i) (hBs i) setT) =
      (fun i => Ma j.+1 (Bs i)).
    by rewrite e.
  by apply: funext=> i; have [_ _ h _] := hVol j.+1 (Bs i) (hBs i).
have hBoth := nu_deformation_cubical_event_and hPair hOrd.
have [a [hAvoid [hCube [[hPL hOL] [hW [hExtW [hV hSeries]]]]]]] :=
  @nu_deformation_integral_geometric_translation_choice R n
    g gi hg hgi hgK hgiK eps heps j (var j.+1 S) (var j (bd j S)) K _ _
    degree errors hm (conj hmS (conj hrS hTau)) (conj hmB (conj hrB hGamma))
    hClosed hErrors hN hBoth.
have [hWFin [hVFin [phi [hInc [hPFin [hLim hBLim]]]]]] := hPL.
have hIndex i : (i <= phi i)%N.
  elim: i => [|i ih]; first exact: leq0n.
  exact: leq_ltn_trans ih (hInc i).
pose v := integral_geometric_weight g eps a j.+1.
pose f := integral_geometric_retraction g gi eps a j.+1.
pose hv := integral_geometric_weight_admissible hg heps a hmn.
pose hf := integral_geometric_retraction_admissible hg hgi hgK hgiK heps a hmn.
pose rt i := Rs (phi i).
pose bt i := Bs (phi i).
pose qt i := Qs (phi i).
pose atop i := As (phi i).
pose ct i := Cs (phi i).
have hOrdTop i P : P \in [:: rt i; bt i; rt i - bt i] ->
    @is_admissible_degree_current R h2 n v j.+1 P := (hOL (phi i)).1 P.
have hOrdLower i P : P \in [:: qt i; atop i; ct i; qt i + atop i;
    bd j (rt i - bt i)] -> @is_admissible_degree_current R h2 n v j P :=
  (hOL (phi i)).2 P.
have hrt i := @hOrdTop i (rt i) (ltac:(by rewrite !in_cons eqxx)).
have hbt i := @hOrdTop i (bt i) (ltac:(by rewrite !in_cons eqxx orbT)).
have hqt i := @hOrdLower i (qt i) (ltac:(by rewrite !in_cons eqxx)).
have hat i := @hOrdLower i (atop i) (ltac:(by rewrite !in_cons eqxx orbT)).
have hct i := @hOrdLower i (ct i) (ltac:(by rewrite !in_cons eqxx !orbT)).
have hqa i := @hOrdLower i (qt i + atop i)
  (ltac:(by rewrite !in_cons eqxx !orbT)).
have hxt i : @is_admissible_current R h2 n v j.+1 (rt i - bt i).
  split.
    by apply: (@hOrdTop i); rewrite !in_cons eqxx !orbT.
  by apply: (@hOrdLower i); rewrite !in_cons eqxx !orbT.
pose rV i := @deformation_variation R h2 n j.+1 (rt i) (hrt i).1.1.1.
pose qV i := @deformation_variation R h2 n j (qt i) (hqt i).1.1.1.
pose aV i := @deformation_variation R h2 n j (atop i) (hat i).1.1.1.
pose bV i := @deformation_variation R h2 n j.+1 (bt i) (hbt i).1.1.1.
have eRV i : rV i = vol j.+1 (rt i) (hR.1.1 (phi i)).
  by rewrite /rV /vol /nu_deformation_integral_variation
    (Prop_irrelevance (hrt i).1.1.1
      (integral_current_normal_supported (hR.1.1 (phi i))).1.1.1).
have eQV i : qV i = vol j (qt i) (hQ.1.1 (phi i)).
  by rewrite /qV /vol /nu_deformation_integral_variation
    (Prop_irrelevance (hqt i).1.1.1
      (integral_current_normal_supported (hQ.1.1 (phi i))).1.1.1).
have eAV i : aV i = vol j (atop i) (hAs (phi i)).
  by rewrite /aV /vol /nu_deformation_integral_variation
    (Prop_irrelevance (hat i).1.1.1
      (integral_current_normal_supported (hAs (phi i))).1.1.1).
have eBV i : bV i = vol j.+1 (bt i) (hBs (phi i)).
  by rewrite /bV /vol /nu_deformation_integral_variation
    (Prop_irrelevance (hbt i).1.1.1
      (integral_current_normal_supported (hBs (phi i))).1.1.1).
have eR : (fun i => W (img (rV i)) j.+1 a) =
    (fun i => W (img (vol j.+1 (rt i) (hR.1.1 (phi i)))) j.+1 a).
  by apply: funext=> i; rewrite eRV.
have eQ : (fun i => W (img (qV i)) j a) =
    (fun i => W (img (vol j (qt i) (hQ.1.1 (phi i)))) j a).
  by apply: funext=> i; rewrite eQV.
have hLimR : extended_order_limit (fun i => W (img (rV i)) j.+1 a)
    (W (img (var j.+1 S)) j.+1 a) by rewrite eR.
have hLimQ : extended_order_limit (fun i => W (img (qV i)) j a)
    (W (img (var j (bd j S))) j a) by rewrite eQ.
have eAr : (fun i => W (img (aV i)) j a) =
    (fun i => W (img (errors 0%N (phi i))) (degree 0%N) a).
  by apply: funext=> i; rewrite eAV.
have eBr : (fun i => W (img (bV i)) j.+1 a) =
    (fun i => W (img (errors 1%N (phi i))) (degree 1%N) a).
  by apply: funext=> i; rewrite eBV.
have hApos i : (0 <= W (img (errors 0%N i)) j a)%E.
  have [hg0 hgR _ _] := hVol j (As i) (hAs i).
  have [hM [hRad _]] := @nu_deformation_integral_geometric_chart_radon R n
    g gi hg hgi hgK hgiK eps heps _ hg0 hgR.
  exact: (nu_deformation_weighted_integral_laws j a hM hRad).2.
have hBpos i : (0 <= W (img (errors 1%N i)) j.+1 a)%E.
  have [hg0 hgR _ _] := hVol j.+1 (Bs i) (hBs i).
  have [hM [hRad _]] := @nu_deformation_integral_geometric_chart_radon R n
    g gi hg hgi hgK hgiK eps heps _ hg0 hgR.
  exact: (nu_deformation_weighted_integral_laws j.+1 a hM hRad).2.
have hLimA : extended_order_limit (fun i => W (img (aV i)) j a) 0.
  rewrite eAr; exact: (nu_deformation_geometric_summable_subsequence_zero
    hIndex hApos (hSeries 0%N)).
have hLimB : extended_order_limit (fun i => W (img (bV i)) j.+1 a) 0.
  rewrite eBr; exact: (nu_deformation_geometric_summable_subsequence_zero
    hIndex hBpos (hSeries 1%N)).
have hAFin i : (W (img (aV i)) j a < +oo)%E.
  rewrite eAV; apply: le_lt_trans _ (hSeries 0%N).
  exact: (@nonnegative_sum_term R nat setT _ (phi i) I).
have hBFin i : (W (img (bV i)) j.+1 a < +oo)%E.
  rewrite eBV; apply: le_lt_trans _ (hSeries 1%N).
  exact: (@nonnegative_sum_term R nat setT _ (phi i) I).
have hRect p P hp := @integral_current_is_rectifiable_supported
  R h2 n Full hFull E p P hp.
have hRectR i := hRect j.+1 (rt i) (hR.1.1 (phi i)).
have hRectB i := hRect j.+1 (bt i) (hBs (phi i)).
have hRectQ i := hRect j (qt i) (hQ.1.1 (phi i)).
have hRectA i := hRect j (atop i) (hAs (phi i)).
have hRectC i := hRect j (ct i) (hCs (phi i)).
have hRrep i := (integral_current_normal_supported (hR.1.1 i)).1.1.1.
have hCar := @nu_deformation_variation_carried R h2 n nu j.+1 E S Rs
  hRrep hS hSE hR.1 hMS.
have hWeak := @nu_deformation_ordinary_variations_weak_limit R h2 n nu j.+1
  E S Rs hRrep hS hSE hR.1 hMS.
have hWeakSub := nu_deformation_compact_measure_limit_subsequence hWeak hIndex.
have eWeak : rV = (fun i => @deformation_variation R h2 n j.+1
    (Rs (phi i)) (hRrep (phi i))).
  apply: funext=> i; rewrite /rV /rt.
  by rewrite (Prop_irrelevance (hrt i).1.1.1 (hRrep (phi i))).
rewrite -eWeak in hWeakSub.
have hProj : upper (fun i => Mnu j.+1
    (@admissible_degree_pushforward R h2 n n v hv f hf j.+1 (rt i) (hrt i)))
    ((scale j.+1)%:E * W (img (measure_restrict (var j.+1 S) (~` K))) j.+1 a)%E.
  move=> e he.
  apply: (@nu_deformation_integral_geometric_projection_eventual R h2 n j nu
    g gi hg hgi hgK hgiK eps heps a hmn rt hrt (smooth_compact_carrier E)
    K hKe (var j.+1 S) e hNu (smooth_compact_is_compact E) hClosed he _ _ _
    hmS hrS hTau hCar hWeakSub hWFin hLimR).
  - by apply: contrapT=> hhn; exact: hAvoid hhn.
  - by move=> i; exists E; exact: hRectR.
  - by move=> i; exact: (@rectifiable_current_support R h2 n j.+1 Full hFull
      E (rt i) (hRectR i)).
have hSmallR : upper (fun i => Fnu E j.+1 (rt i - S)) 0%E.
  move=> e he; have [I hI] := nu_deformation_approximation_error_small he.
  exists I=> i hi; rewrite add0e.
  apply: le_trans (hR.2.2.1 (phi i)) _.
  by rewrite lee_fin; exact: ltW (hI _ (leq_trans hi (hIndex i))).
have hSmallB : upper (fun i => Ma j.+1 (bt i)) 0%E.
  move=> e he.
  have he3 : 0 < e / 3 by rewrite divr_gt0.
  have [I hI] := nu_deformation_approximation_error_small he3.
  exists I=> i hi; rewrite add0e.
  have hI' := hI (phi i) (leq_trans hi (hIndex i)).
  apply: le_trans _ (le_trans (hMassError (phi i)) _).
    rewrite -[Ma j.+1 (bt i) in X in (X <= _)%E]add0e.
    exact: leeD (current_mass_nonnegative _) (lexx _).
  by rewrite lee_fin; lra.
have hF p mu : is_measure mu -> is_radon_measure mu ->
    (W (img mu) p a < +oo)%E -> (0 <= W (img mu) p a < +oo)%E.
  move=> hMu hRad hWF; have [hM [hRadI _]] :=
    @nu_deformation_integral_geometric_chart_radon R n
      g gi hg hgi hgK hgiK eps heps mu hMu hRad.
  by rewrite (nu_deformation_weighted_integral_laws p a hM hRadI).2 hWF.
have hAllFin i : (W (img (rV i)) j.+1 a < +oo)%E /\
    (W (img (qV i)) j a < +oo)%E /\ (W (img (bV i)) j.+1 a < +oo)%E /\
    (W (img (aV i)) j a < +oo)%E.
  rewrite eRV eQV; have [hR0 hQ0] := hPFin i.
  exact: conj hR0 (conj hQ0 (conj (hBFin i) (hAFin i))).
have hScaleI := @nu_deformation_integral_geometric_scale_apply R h2 n nu j
  g gi hg hgi hgK hgiK eps heps a hmn E J c hRJ hCJ
  (@hMap g gi eps a j.+1 hgi hgK heps heps1 hmn hCube) hCube S
  rt bt qt atop ct hrt hbt hqt hat hct hqa hxt _ _ _
  (@hF j.+1 _ hmS hrS hWFin) (@hF j _ hmB hrB hVFin)
  hRectR hRectB hRectQ hRectA hRectC (fun i => eBd (phi i))
  hSmallR hSmallB hProj hAllFin hLimR hLimQ hLimB hLimA.
rewrite -hExt.
apply: le_trans hScaleI _.
rewrite eS in hW; rewrite eB in hV.
have hNC : (0 <= (scale j.+1)%:E)%E by rewrite lee_fin exprn_ge0 ?ler0n.
have hOutside := lee_wpmul2l hNC hExtW.
apply: le_trans (leeD (leeD hOutside (lexx _)) (lexx _)) _.
exact: (@nu_geometric_scalar_bound R n j eps _ _ _ _ _ heps
  hV0 hM0 hB0 hW hV).
Qed.

(** Source for [federer_4_2_26_integral_geometric_null_variation]:
    (4.2.14)^nu of Federer 4.2.26, p. 431, with the script integral
    geometric measure as in 4.2.14, p. 411. *)
Theorem federer_4_2_26_integral_geometric_null_variation j
    (T : C j.+1) (hmn : (j.+1 <= n)%N) (A0 : set X) :
  (0 < nu)%N -> gif j.+1 T -> (Mnu j.+1 T < +oo)%E ->
  @integral_geometric_measure R n j.+1 hmn 1%E A0 = 0%E ->
  varNu j.+1 T [set z : UT | A0 (set_val z)] = 0%E.
Proof.
exact: (@nu_deformation_integral_geometric_null_from_estimate R h2 n nu j
  T hmn A0 (@nu_deformation_integral_geometric_scaled j)).
Qed.
End NuGeometricScaled.
