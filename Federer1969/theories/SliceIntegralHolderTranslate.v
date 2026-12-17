(** Federer (1969), 4.3.11, p. 448: apply the affine integral-flat
    comparison to two translates of the source map. The two weighted
    variations are the moving-ball integrals of 4.3.10, p. 447. *)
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
  SliceTimeProducts SliceTimeDegreeTransport SliceTimeAffineMeasure
  SliceHolderTranslation SliceHolderTranslationTime
  SliceHolderNormalVariation SliceHolderSubsetArithmetic
  IntegralCurrentClassesUP IntegralCurrentInclusions
  MeasureAlmostUP MeasureAlmostBasic MeasureDensityTransfer MeasureUpperAlmostEquality
  SliceIntegralGauge SliceIntegralTimeGauge SliceIntegralHolderDense.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralHolderTranslate.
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
Local Notation Gauge := (@slice_integral_gauge R h2 N k U hU K).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation Tr a b e := (@current_degree_transport R h2 N U hU a b e).
Local Notation eBook := (esym (addnS k j)).
Variable T : C m.
Hypothesis hTI : @is_integral_current_supported_in R h2 N U hU m K T.
Let hTN := @integral_current_normal_supported R h2 N U hU K m T hTI.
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
Local Notation Slice f hf := (@map_slice R h2 N n k U hU f hf TBook hTF).

(** Source for [slice_integral_holder_translate_upper_bound]: in
    Federer 4.3.10, p. 447, translate the two endpoints by the same
    vector so their flat differences are compared on B(o,rho).
    The integral-flat version is 4.3.11, p. 448. *)
Lemma slice_integral_holder_translate_upper_bound (o a z : YT) (rho : R) (v : \bar R) :
  is_measure_subset_integral L1 I
    (partial_function_total (fun t => mu (B (a+t*:(z-a)) rho))) v ->
  (measure_subset_upper_integral Leb (B o rho) (partial_function_total (fun y : YT =>
    Gauge (Slice f hf (y+(z-o))-Slice f hf (y+(a-o))))) <= (NY (z-a)*L^+j)%:E*v)%E.
Proof.
move=> hv.
pose c := o-a.
pose d := a-z.
pose f0 x := euclidean_translation c (f x).
pose hf0 := @metric_local_lipschitz_composition R XT YT YT U setT
  f (@euclidean_translation R n c) (fun _ _ => Logic.I) hf
  (@slice_holder_translation_local R n c).
pose g x := euclidean_translation d (f0 x).
pose hg := @metric_local_lipschitz_composition R XT YT YT U setT
  f0 (@euclidean_translation R n d) (fun _ _ => Logic.I) hf0
  (@slice_holder_translation_local R n d).
pose hFBound := @norm_open_local_lipschitz_compact R X Y NX NY hNX hNY
  U f0 (smooth_compact_carrier K) hU hf0 (smooth_compact_is_compact K) (smooth_compact_in_domain K).
pose hGBound := @norm_open_local_lipschitz_compact R X Y NX NY hNX hNY
  U g (smooth_compact_carrier K) hU hg (smooth_compact_is_compact K) (smooth_compact_in_domain K).
have hFL := @slice_holder_translation_least R N n f c _ L hLeast.
have hGL := @slice_holder_translation_least R N n f0 d _ L hFL.
have hF := least_metric_lipschitz_unique (LipschitzConstant.laws hFBound) hFL.
have hG := least_metric_lipschitz_unique (LipschitzConstant.laws hGBound) hGL.
have hL : Num.max (LipschitzConstant.value hFBound) (LipschitzConstant.value hGBound) = L.
  by rewrite hF hG maxxx.
have hBall : borel_set (B o rho) := closed_borel_set (@metric_closed_ball_closed R YT o rho).
have hB := @federer_4_3_11_integral_homotopy R h2 N j k U hU K T hTI
  f0 g hf0 hg (B o rho) hBall.
fold hFBound hGBound in hB; rewrite hL in hB.
have hStart := @slice_holder_translated_slice R h2 N n k U hU f hf c TBook hTF.
have hEnd := @slice_holder_translated_slice R h2 N n k U hU f0 hf0 d TBook hTF.
have hStart' := @slice_integral_holder_translate_almost R n
  [set y : YT | Slice f0 hf0 y = Slice f hf (y-c)] (-d) hStart.
have hEq : measure_almost_equal Leb
    (partial_function_total (fun y : YT => Gauge (Slice f hf (y+(z-o))-Slice f hf (y+(a-o)))))
    (partial_function_total (fun y : YT => Gauge (Slice g hg y-Slice f0 hf0 y))).
  apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb hStart
    (measure_almost_everywhere_and hLeb hEnd hStart'))).
  move=> y [hy [hgy hfy]].
  have hA : y-c = y+(a-o) by rewrite /c opprB.
  have hZ : (y-d)-c = y+(z-o).
    by rewrite /d /c !opprB -addrA [(a-o)]addrC addrACA addNr addr0.
  change (Slice f0 hf0 (y-d) = Slice f hf ((y-d)-c)) in hfy.
  exists (Gauge (Slice g hg y-Slice f0 hf0 y)); split; last by [].
  by rewrite hgy hfy hy hA hZ.
rewrite /measure_subset_upper_integral
  (@measure_upper_integral_almost_equal R YT Leb hLeb _ _
    (@zero_extension_almost_equal R YT (extended_real_line R) Leb hLeb 0%E (B o rho) _ _ hEq)).
have hL0 := (least_metric_lipschitz_bound hLeast).1.
pose W := NY d * L^+j.
have hW : 0 <= W := mulr_ge0 (real_seminorm_nonnegative hNY.1 d) (exprn_ge0 j hL0).
pose P := @slice_time_affine_measure R h2 N n m j U hU T hTFin f0 g L.
pose Q := @slice_time_affine_measure R h2 N n (k+j) j U hU BT hBTFin f0 g L.
have hP := @slice_holder_translation_time_integral R h2 N n m j U hU T hTFin
  f0 d hf0 L hL0 o rho.
have hQ := @slice_holder_translation_time_integral R h2 N n (k+j) j U hU BT hBTFin
  f0 d hf0 L hL0 o rho.

pose pushed p (S : C p) (hS : (M p S < +oo)%E) := measure_pushforward
  (fun x : UT => (f (set_val x) : YT))
  (@NormalisedCurrent.measure R h2 N p U hU S (@current_finite_mass_representation R h2 N p U hU S hS)).
pose pushed0 p (S : C p) (hS : (M p S < +oo)%E) := measure_pushforward
  (fun x : UT => (f0 (set_val x) : YT))
  (@NormalisedCurrent.measure R h2 N p U hU S (@current_finite_mass_representation R h2 N p U hU S hS)).
have hCenter (t : ST) : (o-t*:d)-c = a+t*:(z-a).
  rewrite /c /d -(opprB z a) scalerN opprK.
  by rewrite opprB [(a-o)]addrC addrACA subrr add0r addrC.
have hOriginal p (S : C p) (hS : (M p S < +oo)%E) (t : ST) :
    pushed0 p S hS (B (o-t*:d) rho) = pushed p S hS (B (a+t*:(z-a)) rho).
  have hPre : (fun x : UT => (f0 (set_val x) : YT)) @^-1` B (o-t*:d) rho =
      (fun x : UT => (f (set_val x) : YT)) @^-1` B (a+t*:(z-a)) rho.
    have hMove : euclidean_translation c (a+t*:(z-a)) = o-t*:d.
      by rewrite -hCenter /euclidean_translation addrC subrK.
    by rewrite -hMove; apply/seteqP; split=> x;
      rewrite /metric_closed_ball /= /f0 (slice_holder_translation_distance c).
  by rewrite /pushed0 /pushed /measure_pushforward hPre.
pose p t := pushed m T hTFin (B (a+t*:(z-a)) rho).
pose q t := pushed (k+j) BT hBTFin (B (a+t*:(z-a)) rho).
have hP' : is_measure_subset_integral L1 I (partial_function_total (fun t => (W%:E * p t)%E)) (P (B o rho)).
  change (is_measure_subset_integral L1 I
    (partial_function_total (fun t : ST => (W%:E * pushed0 m T hTFin (B (o-t*:d)%R rho))%E))
    (P (B o rho))) in hP.
  have eP : (fun t : ST => (W%:E * pushed0 m T hTFin (B (o-t*:d)%R rho))%E) =
            (fun t : ST => (W%:E * p t)%E).
    by apply: funext=> t; rewrite /p hOriginal.
  by rewrite -eP.
have hQ' : is_measure_subset_integral L1 I (partial_function_total (fun t => (W%:E * q t)%E)) (Q (B o rho)).
  change (is_measure_subset_integral L1 I
    (partial_function_total (fun t : ST => (W%:E * pushed0 (k+j)%N BT hBTFin (B (o-t*:d)%R rho))%E))
    (Q (B o rho))) in hQ.
  have eQ : (fun t : ST => (W%:E * pushed0 (k+j)%N BT hBTFin (B (o-t*:d)%R rho))%E) =
            (fun t : ST => (W%:E * q t)%E).
    by apply: funext=> t; rewrite /q hOriginal.
  by rewrite -eQ.
have hPFin := @slice_time_affine_measure_finite R h2 N n m j U hU
  K T hTK hTFin f0 g hf0 hg L hL0.
have hQFin := @slice_time_affine_measure_finite R h2 N n (k+j) j U hU
  K BT hBTK hBTFin f0 g hf0 hg L hL0.
have hp := derivation_measure_law (@slice_time_affine_measure_derivation R h2 N n m j U hU
  K T hTK hTFin f0 g hf0 hg L hL0).
have hq := derivation_measure_law (@slice_time_affine_measure_derivation R h2 N n (k+j) j U hU
  K BT hBTK hBTFin f0 g hf0 hg L hL0).
have hpf : P (B o rho) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hp _)).
  exact: le_lt_trans (measure_mono hp (subsetT _)) hPFin.
have hqf : Q (B o rho) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hq _)).
  exact: le_lt_trans (measure_mono hq (subsetT _)) hQFin.
have hAdd : adde_def (P (B o rho)) (Q (B o rho)).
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
    (partial_function_total (fun t => (W%:E * (p t+q t))%E)) (P (B o rho)+Q (B o rho))%E.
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
    exact: le_lt_trans (measure_mono hPM (subsetT A)) hMF.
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
have hSumEq := measure_integral_unique hS' hComp'.
fold P Q in hB.
rewrite hSumEq in hB.
by rewrite /W /d (real_seminorm_subtract hNY.1 a z) in hB.
Qed.
End SliceIntegralHolderTranslate.
