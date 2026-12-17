(** Federer (1969), 4.3.11, p. 449: identify the constant
    signed coordinate density with the actual multiplicity and
    orientation on the transverse patch. Use 3.2.5, p. 244,
    to move the local action through the inverse chart, and
    the oriented representation of 4.1.31, pp. 389–390. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormClassOneUP
  NormOpenDomainLaws NormBoundedLinearTopology NormClassZeroTopology NormClassOneRestriction
  NormClassHigherRestriction HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric InnerOwnNormTopology
  InnerNormTopologyAdapters EuclideanDistributionMeasureContext EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  EuclideanFullDomainMeasure EuclideanHausdorffLebesgue
  ExteriorGrading AlternatingForms AlternatingPairing EuclideanTopScalarCoordinate
  EuclideanDifferentialOrientationContinuity TangentConeUP EuclideanSubmanifoldUP SubmanifoldOpenRestriction
  SubmanifoldOrientationUP CurrentSpaces CurrentDomain CurrentPointEvaluation CurrentEvaluation CurrentSupportGeometry
  CurrentOpenRestriction CurrentOpenRestrictionSupport CurrentOpenRestrictionLocality CurrentTestOutside
  CurrentOpenRestrictionVariation OpenSubtypeTraceMeasure
  CurrentIntegrationCriterion CurrentCoefficientNorms CurrentOrientationSealed CurrentOpenAmbientVariationSealed
  CurrentTangentPositiveSupport CurrentFlatLipschitzPushforwardSealed CurrentLipschitzLebesgueActionDensity
  CurrentGermLocalGroup CompactSummableMultivectors CompactSummableMultivectorDensity CompactSummableMultivectorAmbient
  LipschitzUP LipschitzBasic
  HausdorffMeasure HausdorffRestrictedLipschitz MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  BorelRegularMeasureUP TopologicalBorel MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralUniqueness RealSubsetIntegralGraph SummableRealFunctionUP LatticeL1ApproximationLaws
  MetricDensities MetricClosedBalls PartialFunctionUP
  SliceTransverseLocalSignedModel SliceTransverseAmbientOrientationField
  SliceTransverseChartDistortion SliceTransverseSignedPatch.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartPatch.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N m : nat.
Hypothesis hPositive : (0<m)%N.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation IT a := (inner_metric_space (@euclidean_inner_productP R a)).
Local Notation U a := (fun _ : E a=>True).
Local Notation hU a := (fun (x:E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation C a := (@current_space R h2 a (U a) (hU a) m).
Local Notation Dt := (@current_test_space R h2 N (U N) (hU N) m).
Local Notation cv := (@current_value R h2 N (U N) (hU N) m).
Local Notation tv := (@current_test_value R h2 N (U N) (hU N) m).
Local Notation st := (@current_test_support R h2 N m (U N) (hU N)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation H := (@hausdorff_measure R (XT N) m).
Local Notation hH := (@hausdorff_measure_is_measure R (XT N) m).
Local Notation BVec := (real_norm_metric_space (@current_vector_mass_real_norm R h2 N m)).
Variable (T:C N) (hT:@is_integration_representable_current R h2 N m (U N) (hU N) T).
Local Notation spt := (@current_support R h2 N (U N) (hU N) m T).
Local Notation G := (@CurrentOpenAmbientVariation.value R h2 N m (U N) (hU N) T hT).
Local Notation Ori := (@CurrentOrientation.value R h2 N m (U N) (hU N) T hT).
Variables (A W : set (XT N)) (V : set (XT m)) (K : set (IT m)).
Hypotheses (hA : @is_euclidean_submanifold R N m 1 A) (hW : open W) (hV : open V)
  (hK : compact K) (hKV:K `<=` V).
Variables (Phi : E N->E m) (Psi : E m->E N) (J : E m->Hom (E m) (E N)).
Hypotheses (hPhi : norm_class_zero (NX N) (NX m) (U N) Phi)
  (hPsi : is_norm_class_one_field (NX m) (NX N) (U m) Psi J)
  (hLip : @is_metric_lipschitz R (XT m) (XT N) (U m) Psi)
  (hLi : @is_metric_lipschitz R (IT m) (IT N) (U m) Psi)
  (hInto : forall u,V u -> W (Psi u) ->
    [/\ A (Psi u), Phi (Psi u)=u, injective (J u) &
      norm_tangent_cone (NX N) A (Psi u)=range (J u)])
  (hOut : forall x,A x -> W x -> K (Phi x) /\ Psi (Phi x)=x).
Local Notation hLocal := (@metric_lipschitz_is_local R (XT m) (XT N) (U m) Psi hLip).
Variable xi : @compact_summable_multivector_space R h2 m m (U m) (hU m).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 m m (U m) (hU m) xi).
Local Notation r := (fun u=>@euclidean_top_scalar_coordinate R h2 m (raw u)).
Local Notation Q := (@compact_summable_multivector_current R h2 m m (U m) (hU m) xi).
Local Notation hQ := (@current_lipschitz_lebesgue_action_density_flat R h2 m m (U m) (hU m) xi).
Local Notation P := (@CurrentFlatLipschitzPushforward.value R h2 m N m
  (U m) (U N) (hU m) (hU N) Psi (fun _ _=>Logic.I) hLocal Q hQ).
Hypotheses (hOff : measure_almost_everywhere_on Leb (~` K) [set u | r u=0])
  (hPlateau : forall psi : Dt, st psi `<=` W -> cv P psi=cv T psi).
Variables (O : set (XT m)) (u : E m) (c : R).
Hypotheses (hO : open O) (hu : O u) (huV : V u) (huW : W (Psi u))
  (hConst : measure_almost_everywhere_on Leb O [set w | r w=c]).
Local Notation x := (Psi u).
Local Notation xU := (@euclidean_full_domain_point R N x).
Local Notation sign := (if c<0 then -1 else 1).

(** Source for [slice_transverse_chart_patch]: the value and
    orientation at the prescribed point in Federer 4.3.11,
    p. 449, with the original current's support and variation. *)
Theorem slice_transverse_chart_patch :
  (spt x <-> c!=0) /\
  (c!=0 -> partial_function_graph (@metric_density R (XT N) m G) x (`|c|)%:E /\
    partial_function_graph Ori xU (sign*:euclidean_differential_orientation (J u))).
Proof.
pose V0 := V `&` O.
pose W0 := W `&` (Phi @^-1` V0).
pose V1 := V0 `&` (Psi @^-1` W0).
pose A0 := A `&` W0.
have hV0 : @open (XT m) V0 := openI hV hO.
have hPTop : continuous (fun a : XT N=>(Phi a:XT m)).
  move=> a; exact: (@norm_class_zero_continuous_at R (E N) (E m) (NX N) (NX m)
    (hNX N) (hNX m) (U N) Phi a hPhi Logic.I).
have hPsiTop : continuous (fun a : XT m=>(Psi a:XT N)).
  move=> a; exact: (@norm_class_zero_continuous_at R (E m) (E N) (NX m) (NX N)
    (hNX m) (hNX N) (U m) Psi a (norm_class_one_zero hPsi) Logic.I).
have hW0 : @open (XT N) W0.
  exact: (openI hW ((@continuousP (XT N) (XT m) Phi).1 hPTop V0 hV0)).
have hV1 : @open (XT m) V1.
  exact: (openI hV0 ((@continuousP (XT m) (XT N) Psi).1 hPsiTop W0 hW0)).
have hW0i y : W0 y -> norm_domain_interior (NX N) W0 y.
  by move=> hy; apply/(@norm_domain_interior_neighbourhood R (E N) (NX N) (hNX N) W0 y);
  exact: open_nbhs_nbhs (conj hW0 hy).
have [hxA hxP huJ _] := @hInto u huV huW.
have hxW0 : W0 x.
  split; first exact: huW.
  change (V0 (Phi x)); rewrite hxP; by split.
have huV1 : V1 u by split; first split.
have hV1K : V1 `<=` K.
  move=> v [hv hvW].
  have [hAv hPv _ _] := @hInto v hv.1 hvW.1.
  have h := (@hOut (Psi v) hAv hvW.1).1.
  by rewrite hPv in h.
have hMaps y : A0 y -> V1 (Phi y) /\ Psi (Phi y)=y.
  move=> [hy hyW]; have [_ e] := @hOut y hy hyW.1.
  split; last exact: e.
  split; first exact: hyW.2.
  by change (W0 (Psi (Phi y))); rewrite e.
have hInto1 v : V1 v -> A (Psi v) /\ W0 (Psi v) /\ Phi (Psi v)=v.
  move=> [hv hvW]; have [ha hp _ _] := @hInto v hv.1 hvW.1.
  by split=> //; split.
have eA : Psi @` V1=A0.
  apply/seteqP; split=> y.
  - move=> [v hv <-]; have [ha [hw _]] := @hInto1 v hv.
    by split.
  move=> hy; have [hv e] := @hMaps y hy; by exists (Phi y).
have hV1I : @open (IT m) V1.
  exact: (@inner_norm_openP R (E m) (@euclidean_inner_product R m) (@euclidean_inner_productP R m) V1).2 hV1.
have hMeas := @borel_regular_borel_measurable R (IT m) Leb hLeb (@euclidean_lebesgue_borel_regular R m)
  V1 (open_borel_set hV1I).
have hA0 := @euclidean_submanifold_open_restriction R N m 1 A W0 hA hW0.
have hFinite : (H A0< +oo)%E.
  have [l hl] := hLi.
  have h := @hausdorff_lipschitz_on_bound R (IT m) (IT N) (U m) Psi l m V1 hl.2 (subsetT _).
  rewrite eA (euclidean_hausdorff_spherical_lebesgue V1).1 in h.
  rewrite inner_own_norm_hausdorff.
  apply: le_lt_trans h _.
  have hBound := @measure_mono R (IT m) Leb hLeb V1 K hV1K.
  have hFin := le_lt_trans hBound (@euclidean_compact_finite R m K hK).
  have h0 : Leb V1 \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative hLeb V1)).
  rewrite -(fineK h0) -EFinM.
  exact: ltry.
have hConst1 : measure_almost_everywhere_on Leb V1 [set w | r w=c].
  apply: (@measure_null_subset R (IT m) Leb hLeb _ _ _ hConst).
  by move=> v [hv hn]; split=> //; exact: hv.1.2.
pose eta y : BVec := euclidean_differential_orientation (J (Phi y)).
pose hwU : W0 `<=` U N := subsetT _.
pose Res := @current_open_restriction R h2 N m W0 (U N) hW0i (hU N) hwU T.
pose Ext := @current_open_test_extension R h2 N m W0 (U N) hW0i (hU N) hwU.
pose Dt0 := @current_test_space R h2 N W0 hW0i m.
pose tv0 := @current_test_value R h2 N W0 hW0i m.
pose cv0 := @current_value R h2 N W0 hW0i m.
have hModel (psi : Dt0) :
    is_measure_subset_integral H A0 (real_total_integrand (fun y=>c*pairing (eta y) (tv0 psi y)))
      (cv0 Res psi)%:E.
  have hEOff : measure_almost_everywhere Leb [set v | V1 v \/ r v=0 \/ tv (Ext psi) (Psi v)=0].
    have hZ := (measure_almost_everywhere_on_implication Leb _ _).1 hOff.
    apply: (@measure_almost_everywhere_mono R (E m) Leb hLeb _ _ _ hZ)=> v hv.
    case: (pselect (K v))=> hkv; last by right; left; exact: hv hkv.
    case: (pselect (W0 (Psi v)))=> hw; last first.
    - right; right.
      rewrite (@current_open_test_extension_values R h2 N m W0 (U N) hW0i (hU N) hwU psi (Psi v)).
      exact: (@current_test_value_outside R h2 N m W0 hW0i psi (Psi v) hw).
    have hv0 := @hKV v hkv.
    have [_ he _ _] := @hInto v hv0 hw.1.
    have hp : V0 (Phi (Psi v)) := hw.2.
    by left; split=> //; rewrite he in hp.
  have hInjective v : V1 v -> injective (J v).
    by move=> hv; have [_ _ hj _] := @hInto v hv.1.1 hv.2.1.
  have hI := @slice_transverse_local_signed_model R h2 m N Psi J hLip hLi hPsi V1 Phi
    hMeas (fun v hv=>proj2 (proj2 (@hInto1 v hv))) xi c hInjective hConst1 (Ext psi) hEOff.
  have hpExt : st (Ext psi) `<=` W.
    rewrite (@current_open_test_extension_support R h2 N m W0 (U N) hW0i (hU N) hwU psi).
    by move=> y hy; exact: hy.1.1.
  have eH : @hausdorff_measure R (IT N) m=H.
    apply: funext=> B.
    exact: (esym (@inner_own_norm_hausdorff R (E N) (@euclidean_inner_product R N)
      (@euclidean_inner_productP R N) m B)).
  rewrite eA (@hPlateau (Ext psi) hpExt) -(@current_open_restriction_evaluation R h2 N m W0 (U N)
    hW0i (hU N) hwU T psi) eH in hI.
  have e : tv (Ext psi)=tv0 psi.
    by apply: funext=> y; rewrite current_open_test_extension_values.
  have eVal : (fun y=>pairing (c*:eta y) (tv0 psi y))=
      (fun y=>c*pairing (eta y) (tv0 psi y)).
    by apply: funext=> y; rewrite (bilZl (@pairing_bilinear R (E N) R^o m)).
  rewrite e in hI.
  exact: (eq_ind _ (fun F=>is_measure_subset_integral H A0 (real_total_integrand F) (cv0 Res psi)%:E)
    hI _ eVal).
have hNot0 : spt x -> c!=0.
  move=> hx; apply/eqP=> hc.
  have hRes : Res=0.
    apply: (@current_values_extensional R h2 N m W0 hW0i)=> psi.
    rewrite (linear0 (@current_value R h2 N W0 hW0i m)) hom_zeroE.
    have hI := hModel psi; rewrite hc in hI.
    have hZ := (@real_subset_integral_total R (XT N) H A0 _ (fun _=>0) (cv0 Res psi)%:E
      (fun a _=>esym (mul0r _)) (fun _ _=>erefl _)).1 hI.
    exact: (EFin_inj (measure_integral_unique hZ (@real_total_zero_integral R (XT N) H hH))).
  have hRS : @current_support R h2 N W0 hW0i m Res x.
    by rewrite current_open_restriction_support; split.
  rewrite hRes in hRS.
  exact: (@current_zero_has_empty_support R h2 N m W0 hW0i x hRS).
have hPoint : c!=0 -> partial_function_graph (@metric_density R (XT N) m G) x (`|c|)%:E /\
    partial_function_graph Ori xU (sign*:euclidean_differential_orientation (J u)).
  move=> hc.
  have hV1i v : V1 v -> norm_domain_interior (NX m) V1 v.
    by move=> hv; apply/(@norm_domain_interior_neighbourhood R (E m) (NX m) (hNX m) V1 v);
      exact: open_nbhs_nbhs (conj hV1 hv).
  have hJ1 := @norm_class_one_field_open_restriction R (E m) (E N) (NX m) (NX N)
    (U m) V1 Psi J (subsetT _) hV1i hPsi.
  have hPhi0 : norm_class_zero (NX N) (NX m) W0 Phi.
    exact: (@norm_class_zero_open_restriction R (E N) (E m) (NX N) (NX m)
      (U N) W0 Phi (subsetT _) hW0i hPhi).
  have hInj v : V1 v -> injective (J v).
    by move=> hv; have [_ _ h _] := @hInto v hv.1.1 hv.2.1.
  have hTan v : V1 v -> norm_tangent_cone (NX N) A (Psi v)=range (J v).
    by move=> hv; have [_ _ _ h] := @hInto v hv.1.1 hv.2.1.
  have hEta := @slice_transverse_ambient_orientation_field R h2 N m A W0 V1 Phi Psi J
    hW0i hPhi0 hJ1 hInj hTan hMaps.
  have hD := @slice_transverse_chart_density_one R m N W0 V1 A0 Psi Phi J u huV1 (@hInj u huV1)
    hJ1 hPhi0 (fun v hv=>conj (conj (@hInto1 v hv).1 (@hInto1 v hv).2.1) (@hInto1 v hv).2)
    (fun y hy _=>@hMaps y hy).
  have hD0 : partial_function_graph (@metric_density R (XT N) m (measure_restrict H A0)) x 1%E.
    have eH : H=@hausdorff_measure R (IT N) m by apply: funext=> S; exact: inner_own_norm_hausdorff.
    rewrite eH.
    have eBall a : @metric_closed_ball R (XT N) x a=@metric_closed_ball R (IT N) x a.
      apply/seteqP; split=> y; by rewrite /metric_closed_ball /= real_norm_metric_distanceE inner_metric_distanceE.
    have e : @metric_ball_density R (XT N) m (measure_restrict (@hausdorff_measure R (IT N) m) A0) x =
      @metric_ball_density R (IT N) m (measure_restrict (@hausdorff_measure R (IT N) m) A0) x.
      by apply: funext=> a; rewrite /metric_ball_density eBall.
    apply/metric_density_graph; rewrite /upper_metric_density /lower_metric_density e.
    exact: (metric_density_graph _ _ _ _).1 hD.
  pose a0 : set_type A0 := exist _ x (mem_set (conj hxA hxW0)).
  have hP0 := @slice_transverse_signed_patch R h2 N m hPositive (U N) W0 (hU N) hW0i hwU hW0
    T hT A0 eta c (fun _ ha=>ha.2) hA0 hEta hFinite hc hModel a0 hD0.
  have ePoint : @current_open_domain_inclusion R N W0 (U N) hwU
      (@open_subtype_inclusion (XT N) A0 W0 (fun _ ha=>ha.2) a0) = xU.
    by apply: val_inj.
  split; first exact: hP0.1.
  have hOri := hP0.2; rewrite ePoint in hOri.
  change (partial_function_graph Ori xU (sign*:eta x)) in hOri.
  by rewrite /eta hxP in hOri.
split; last exact: hPoint.
split; first exact: hNot0.
move=> hc.
have h := ((@metric_density_graph R (XT N) m G x (`|c|)%:E).1 (@hPoint hc).1).1.
apply: (@current_tangent_positive_density_in_support R h2 N m T hT x).
change ((0 < @upper_metric_density R (XT N) m G x)%E).
by rewrite h lte_fin normr_gt0.
Qed.
End ChartPatch.
