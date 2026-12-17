(** Federer (1969), 4.3.10, p. 447: apply 4.3.9(3)
    to the translate by a-z and identify the two
    weighted variations on the moving target ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanAdditiveGroup
  CurrentDomain CurrentSpaces CurrentBoundary CurrentBoundarySupport CurrentDegreeTransport
  CurrentMassSealed NormalCurrentsUP NormalCurrentBoundary IntegralCurrentUnionInclusions
  CurrentIntegrationCriterion CurrentMassRepresentation CurrentFiniteMassRepresentation NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  FlatCurrentsUP SmoothCompactSet
  CurrentFlatNorm LipschitzUP LipschitzBasic LipschitzConstantSealed OpenLocalLipschitzCompact
  MetricLocalLipschitzComposition MetricClosedBalls TopologicalBorel
  EuclideanLebesgueDimensions RealMetricBackground LebesgueScalarMeasure
  MeasureUP MeasureBasic MeasurePushforward MeasureDerivationContext
  MeasureIntegralUP MeasureSubsetIntegral MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence ExtendedRealOrderTopology ExtendedRealPartial
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialExtendedArithmetic
  MapSliceBallForm MapSliceCurrent MapSliceContinuity MapSliceDefinition
  SliceTimeProducts SliceTimeDegreeTransport SliceTimeAffineMeasure SliceTimeAffineEstimate
  SliceHolderTranslation SliceHolderTranslatedBall SliceHolderContractionIntegral SliceHolderTranslationTime
  SliceHolderNormalVariation SliceHolderSubsetArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderTranslatedEstimate.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N j k : nat.
Local Notation n := (j.+1).
Local Notation m := ((k+j).+1).
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation ST := (real_line_metric R).
Local Notation I := ([set t : ST | t \in `[(0:R),1]]).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (lebesgue_scalar_is_measure R).
Local Notation B y r := (@metric_closed_ball R [the metricType R of YT] y r).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation UT := (current_domain R N U).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation M d := (@CurrentMass.value R h2 N d U hU).
Local Notation FK := (@current_flat_norm R h2 N k U hU K).
Local Notation Tr a b e := (@current_degree_transport R h2 N U hU a b e).
Local Notation eBook := (esym (addnS k j)).
Variable T : C m.
Hypothesis hTN : @normal_currents_supported_in R h2 N U hU m K T.
Local Notation BT := (@current_boundary R h2 N (k+j) U hU T).
Let hBTNormal := @normal_current_boundary R h2 N U hU (k+j) T hTN.1.
Let hBTSupport :
  @current_support R h2 N U hU (k+j) BT `<=` smooth_compact_carrier K.
Proof.
by move=> x hx; apply: hTN.2; exact: current_boundary_support_subset hx.
Qed.
Let hTK := @map_slice_normal_flat R h2 N U hU m K T hTN.
Let hBTK := @map_slice_normal_flat R h2 N U hU (k+j) K BT (conj hBTNormal hBTSupport).
Let hTFin := (@normal_current_is_flat_finite_mass R h2 N m U hU T hTN.1).2.
Let hBTFin := (@normal_current_is_flat_finite_mass R h2 N (k+j) U hU BT hBTNormal).2.
Let TBook := Tr m (k+n) eBook T.
Let hTF : @is_flat_current R h2 N (k+n) U hU TBook :=
  ex_intro _ K (@slice_time_flat_transport_supported R h2 N U hU m (k+n) eBook K T hTK).
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Variable L : R.
Hypothesis hLeast : @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) f L.
Local Notation mu := (@slice_holder_normal_variation R h2 N n (k+j) U hU T hTN.1 f).
Local Notation contract g hg y rho := (@map_slice_form_contraction R h2 N n k U hU
  g hg TBook hTF (@map_slice_ball_form R h2 n y rho)).

(** Source for [slice_holder_translated_contraction_bound]: the first
    two inequalities in Federer 4.3.10, p. 447. The translate
    has the same least Lipschitz constant, so the image terms
    of 4.3.9(3), pp. 445–446, have the common weight. *)
Lemma slice_holder_translated_contraction_bound (a z : YT) (rho : R) (v : \bar R) :
  is_measure_subset_integral L1 I
    (partial_function_total (fun t => mu (B (a+t*:(z-a)) rho))) v ->
  (FK (contract f hf z rho-contract f hf a rho) <= (NY (z-a)*L^+j)%:E*v)%E.
Proof.
move=> hv.
pose d := a-z.
pose g x := euclidean_translation d (f x).
pose hg := @metric_local_lipschitz_composition R XT YT YT U setT
  f (@euclidean_translation R n d) (fun _ _ => Logic.I) hf
  (@slice_holder_translation_local R n d).
pose hFBound := @norm_open_local_lipschitz_compact R X Y NX NY hNX hNY
  U f (smooth_compact_carrier K) hU hf (smooth_compact_is_compact K) (smooth_compact_in_domain K).
pose hGBound := @norm_open_local_lipschitz_compact R X Y NX NY hNX hNY
  U g (smooth_compact_carrier K) hU hg (smooth_compact_is_compact K) (smooth_compact_in_domain K).
have hF := least_metric_lipschitz_unique (LipschitzConstant.laws hFBound) hLeast.
have hGL := @slice_holder_translation_least R N n f d _ L hLeast.
have hG := least_metric_lipschitz_unique (LipschitzConstant.laws hGBound) hGL.
have hL : Num.max (LipschitzConstant.value hFBound) (LipschitzConstant.value hGBound) = L.
  by rewrite hF hG maxxx.
have hBall : borel_set (B a rho) := closed_borel_set (@metric_closed_ball_closed R YT a rho).
have [b [hb hB]] := @federer_4_3_9_3 R h2 N j k U hU K T hTN f g hf hg (B a rho) hBall.
fold hFBound hGBound in hB; rewrite hL in hB.
have hCs := @slice_holder_contraction_difference_flat_bound R h2 N n k U hU K
  f g hf hg TBook hTF a rho b%:E hb.
have hShift : euclidean_translation (-d) a = z.
  by rewrite /euclidean_translation /d opprB subrK.
rewrite (@slice_holder_translated_ball_contraction R h2 N n k U hU f hf d TBook hTF a rho)
  hShift in hCs.
have hL0 := (least_metric_lipschitz_bound hLeast).1.
pose W := NY d * L^+j.
have hW : 0 <= W := mulr_ge0 (real_seminorm_nonnegative hNY.1 d) (exprn_ge0 j hL0).
pose P := @slice_time_affine_measure R h2 N n m j U hU T hTFin f g L.
pose Q := @slice_time_affine_measure R h2 N n (k+j) j U hU BT hBTFin f g L.
have hP := @slice_holder_translation_time_integral R h2 N n m j U hU T hTFin
  f d hf L hL0 a rho.
have hQ := @slice_holder_translation_time_integral R h2 N n (k+j) j U hU BT hBTFin
  f d hf L hL0 a rho.
have hd t : a-t*:d = a+t*:(z-a) by rewrite /d -(opprB z a) scalerN opprK.
pose pushed p (S : C p) (hS : (M p S < +oo)%E) := measure_pushforward
  (fun x : UT => (f (set_val x) : YT))
  (@NormalisedCurrent.measure R h2 N p U hU S (@current_finite_mass_representation R h2 N p U hU S hS)).
pose p t := pushed m T hTFin (B (a+t*:(z-a)) rho).
pose q t := pushed (k+j) BT hBTFin (B (a+t*:(z-a)) rho).
have hP' : is_measure_subset_integral L1 I (partial_function_total (fun t => (W%:E * p t)%E)) (P (B a rho)).
  change (is_measure_subset_integral L1 I
    (partial_function_total (fun t : ST => (W%:E * pushed m T hTFin (B (a-t*:d)%R rho))%E))
    (P (B a rho))) in hP.
  have eP : (fun t : ST => (W%:E * pushed m T hTFin (B (a-t*:d)%R rho))%E) =
            (fun t : ST => (W%:E * p t)%E).
    by apply: funext=> t; rewrite /p hd.
  by rewrite -eP.
have hQ' : is_measure_subset_integral L1 I (partial_function_total (fun t => (W%:E * q t)%E)) (Q (B a rho)).
  change (is_measure_subset_integral L1 I
    (partial_function_total (fun t : ST => (W%:E * pushed (k+j)%N BT hBTFin (B (a-t*:d)%R rho))%E))
    (Q (B a rho))) in hQ.
  have eQ : (fun t : ST => (W%:E * pushed (k+j)%N BT hBTFin (B (a-t*:d)%R rho))%E) =
            (fun t : ST => (W%:E * q t)%E).
    by apply: funext=> t; rewrite /q hd.
  by rewrite -eQ.
have hPFin := @slice_time_affine_measure_finite R h2 N n m j U hU
  K T hTK hTFin f g hf hg L hL0.
have hQFin := @slice_time_affine_measure_finite R h2 N n (k+j) j U hU
  K BT hBTK hBTFin f g hf hg L hL0.
have hp := derivation_measure_law (@slice_time_affine_measure_derivation R h2 N n m j U hU
  K T hTK hTFin f g hf hg L hL0).
have hq := derivation_measure_law (@slice_time_affine_measure_derivation R h2 N n (k+j) j U hU
  K BT hBTK hBTFin f g hf hg L hL0).
have hpf : P (B a rho) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hp _)).
  exact: le_lt_trans (measure_mono hp (subsetT _)) hPFin.
have hqf : Q (B a rho) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hq _)).
  exact: le_lt_trans (measure_mono hq (subsetT _)) hQFin.
have hAdd : adde_def (P (B a rho)) (Q (B a rho)).
  by rewrite -(fineK hpf) -(fineK hqf).
have hSum := slice_holder_subset_add hL1 hP' hQ' hAdd.
have hMu := (@slice_holder_normal_variation_laws R h2 N n (k+j) U hU
  T hTN.1 f hf K hTN.2).1.
have hComp := @slice_holder_subset_nonnegative_scale R ST L1 hL1 I
  (fun t => mu (B (a+t*:(z-a)) rho)) v W%:E (fun t _ => measure_nonnegative hMu _)
  ltac:(by rewrite lee_fin) hv.
have hComp' : is_measure_subset_integral L1 I
    (partial_function_total (fun t => (W%:E * (p t+q t))%E)) (W%:E * v)%E := hComp.
have hS' : is_measure_subset_integral L1 I
    (partial_function_total (fun t => (W%:E * (p t+q t))%E)) (P (B a rho)+Q (B a rho))%E.
  apply: (measure_integral_graph_equivalent _ hSum)=> t b'.
  case: (pselect (I t))=> ht; last by rewrite !partial_function_zero_extension_off.
  rewrite !(@partial_function_zero_extension_on _ _ 0%E I _ t b' ht)
    partial_extended_function_add_graph.
  have hFinite p0 (S : C p0) (hS : (M p0 S< +oo)%E) A : pushed p0 S hS A \is a fin_num.
    pose hRep := @current_finite_mass_representation R h2 N p0 U hU S hS.
    have hm := distribution_representation_measure (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 N p0 U hU S hRep)).
    have hMF : (pushed p0 S hS setT < +oo)%E.
      by rewrite /pushed /measure_pushforward preimage_setT -current_represented_mass_total.
    have hPM : is_measure (pushed p0 S hS) :=
      @measure_pushforward_is_measure R UT YT (fun x : UT => (f (set_val x) : YT)) _ hm.
    rewrite (ge0_fin_numE (measure_nonnegative hPM A)).
    exact: le_lt_trans (measure_mono hPM (subsetT _)) hMF.
  have hp0 : p t \is a fin_num := hFinite _ T hTFin _.
  have hq0 : q t \is a fin_num := hFinite _ BT hBTFin _.
  change ((exists a' c', (W%:E * p t)%E = a' /\ (W%:E * q t)%E = c' /\
      extended_add a' c' = Some b') <-> (W%:E * (p t+q t))%E = b').
  rewrite -(fineK hp0) -(fineK hq0) -!EFinD -!EFinM.
  split.
  - move=> [a' [c' [ha' [hc' hab']]]].
    rewrite -ha' -hc' /extended_add /= -EFinD in hab'.
    by case: hab'=> <-; rewrite mulrDr.
  - move=> he; subst b'.
    eexists _, _; split; first exact: erefl.
    split; first exact: erefl.
    by rewrite /extended_add /= -EFinD mulrDr.
have hEq := measure_integral_unique hS' hComp'.
fold P Q in hB.
rewrite hEq in hB.
apply: le_trans hCs _.
by rewrite /W /d (real_seminorm_subtract hNY.1 a z) in hB.
Qed.
End SliceHolderTranslatedEstimate.
