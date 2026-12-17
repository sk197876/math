(** Federer (1969), 4.3.11, p. 448: average the two integral-flat
    comparisons through the midpoint ball as in 4.3.10, pp. 447–448.
    The left side is an upper integral of actual slice differences. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentBoundary CurrentPointEvaluation CurrentDegreeTransport NormalCurrentsUP
  CurrentFlatNorm CurrentFlatDualSeminormBasic CurrentFlatDualSeminormSealed
  CurrentFlatFormSeminormLaws ExtendedSupremumUP
  FlatCurrentsUP LipschitzUP LipschitzBasic MetricClosedBalls RealPower
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanRadonNormPresentation EuclideanLebesgueCompactInner RealMetricBackground LebesgueScalarMeasure
  MeasureUP MeasureBasic BorelRegularMeasureUP RadonBorelRegularity TopologicalBorel
  MeasureIntegralUP MeasureSubsetIntegral ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionality
  PartialZeroExtension ParameterizedIntegral
  MapSliceBallForm MapSliceCurrent MapSliceDefinition MapSliceContinuity
  SliceTimeDegreeTransport SliceHolderNormalVariation
  SliceHolderAveragedTime SliceHolderBallGeometry SliceHolderMidpointBalls
  SliceHolderConstantAverage SliceHolderBallNormalization
  NormalCurrentBoundary IntegralCurrentUnionInclusions IntegralCurrentClassesUP IntegralCurrentInclusions
  NormalisedCurrentSealed CurrentMassSealed CurrentFiniteMassRepresentation CurrentMassRepresentation
  CurrentDomain MeasurePushforward EuclideanLebesgueBoxes
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralBounds MeasureIntegralComparison
  MeasureSubsetConstantIntegral MeasureDensityNullSets MeasureBoundGraphEquivalence
  SliceTimeEndpointBounds SliceIntegralGauge SliceIntegralHolderDense.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralHolderAverage.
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
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation alpha := (euclidean_unit_ball_volume R n).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation E := (@current_value R h2 N U hU k).
Local Notation Q := (@current_flat_test_seminorm R h2 N k U hU K).
Local Notation Gauge := (@slice_integral_gauge R h2 N k U hU K).
Local Notation IFlat := (@is_integral_flat_current_supported_in R h2 N U hU k K).
Local Notation Tr a b e := (@current_degree_transport R h2 N U hU a b e).
Local Notation eBook := (esym (addnS k j)).
Variable T : C m.
Hypothesis hTI : @is_integral_current_supported_in R h2 N U hU m K T.
Let hTN := @integral_current_normal_supported R h2 N U hU K m T hTI.
Let TBook := Tr m (k+n) eBook T.
Let hTF : @is_flat_current R h2 N (k+n) U hU TBook :=
  ex_intro _ K (@slice_time_flat_transport_supported R h2 N U hU m (k+n) eBook K T
    (@map_slice_normal_flat R h2 N U hU m K T hTN)).
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Variable L : R.
Hypothesis hLeast : @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) f L.
Local Notation mu := (@slice_holder_normal_variation R h2 N n (k+j) U hU T hTN.1 f).
Local Notation Slice := (@map_slice R h2 N n k U hU f hf TBook hTF).
Local Notation UBound o a z r := (measure_subset_upper_integral Leb (B o%R r)
  (partial_function_total (fun y : YT => Gauge (Slice (y+(z-o))-Slice (y+(a-o)))))).
Variable V : set YT.
Variables gamma delta : R.
Hypotheses (hGamma : 0 <= gamma) (hDelta : 0 < delta).
Hypothesis hGrowth : forall y s, 0 < s -> B y s `<=` V ->
  (mu (B y s) <= (alpha * gamma * real_power s (n%:R-1+delta))%:E)%E.
Local Notation modulus a b := (L^+j * real_power 2 (2-delta) * gamma / delta * real_power (NY (a-b)) delta).

Hypothesis hFibres : measure_almost_everywhere Leb [set y : YT | IFlat (Slice y)].
Hypothesis hTranslate : forall (o a z : YT) (rho : R) (v : \bar R),
  is_measure_subset_integral L1 I
    (partial_function_total (fun t => mu (B (a+t*:(z-a)) rho))) v ->
  (UBound o a z rho <= (NY (z-a)*L^+j)%:E*v)%E.

(** Source for [slice_integral_holder_average]: Federer's midpoint
    calculation in 4.3.10, pp. 447–448, with the replacement in 4.3.11,
    p. 448. The triangle inequality is used before the average in the
    intermediate point, so only the two mass majorants are integrated
    in that variable. *)
Theorem slice_integral_holder_average (a b : YT) (rho : R) :
  0 < rho -> B (2^-1 *: (a+b)) (NY (a-b)/2+rho) `<=` V ->
  (UBound a b a rho <= (modulus a b)%:E * Leb (B a rho))%E.
Proof.
move=> hRho hWindow.
have hL := (least_metric_lipschitz_bound hLeast).1.
have hLJ := exprn_ge0 j hL.
have hAlpha := (euclidean_unit_ball_volumeE R n).2.
have hMod (x y : YT) : 0 <= modulus x y.
  by rewrite !mulr_ge0 ?invr_ge0 ?hLJ ?hGamma ?(ltW hDelta) ?real_power_nonnegative.
case: (pselect (a=b))=> [->|hab].
- rewrite /measure_subset_upper_integral.
  have he : partial_function_zero_extension (0 : extended_real_line R) (B b rho)
    (partial_function_total (fun y : YT => Gauge (Slice (y+(b-b))-Slice (y+(b-b))))) =
    partial_function_total (fun _ : YT => 0%E).
    apply: partial_function_graph_extensionality=> y v.
    case: (pselect (B b rho y))=> hy.
    + by rewrite partial_function_zero_extension_on // /= subrr slice_integral_gauge_zero.
    by rewrite partial_function_zero_extension_off.
  rewrite he (measure_upper_extended_zero hLeb).
  exact: mule_ge0 (ltac:(by rewrite lee_fin) : (0 <= (modulus b b)%:E)%E)
    (measure_nonnegative hLeb _).
pose d := NY (a-b).
have hd : 0 < d.
  rewrite /d (real_norm_positive hNY.1 hNY.2) subr_eq0.
  exact/eqP.
pose c := (2:R)^-1 *: (a+b).
pose r := d/2.
have hr : 0 < r by rewrite /r divr_gt0 // ltr0n.
have [ha hb] := @slice_holder_midpoint_ball_endpoints R n a b.
have [hm [hReg hCount]] := @slice_holder_normal_variation_laws R h2 N n (k+j) U hU
  T hTN.1 f hf K hTN.2.
pose F (y z : YT) t := mu (B (y+t *: (z-y)) rho).
pose J y := parameterized_integral L1 (fun z =>
  partial_function_zero_extension 0%E I (partial_function_total (F y z))).
have hTime0 y z w : partial_function_graph (J y) z w -> (0 <= w)%E.
  rewrite parameterized_integral_specification=> hW.
  apply: (@slice_holder_subset_integral_ge0 R ST L1 hL1 I _ _ hW)=> t u _.
  change (F y z t = u -> (0 <= u)%E).
  by move=> <-; exact: measure_nonnegative hm _.
have hJ0 y w : is_measure_subset_integral Leb (B c r) (J y) w -> (0 <= w)%E.
  move=> hW; apply: (@slice_holder_subset_integral_ge0 R YT Leb hLeb (B c r) _ _ hW)=> z u _.
  exact: hTime0.
pose H := alpha^+2 * gamma * rho^+n * real_power r (n%:R-1+delta)/delta.
have [va [hVa hBa]] := @slice_holder_averaged_time R n mu hm hReg hCount V gamma delta
  hGamma hDelta hGrowth a c r rho hr hRho ha hWindow.
have [vb [hVb hBb]] := @slice_holder_averaged_time R n mu hm hReg hCount V gamma delta
  hGamma hDelta hGrowth b c r rho hr hRho hb hWindow.
have hva : va \is a fin_num.
  by rewrite (ge0_fin_numE (hJ0 a va hVa)); exact: le_lt_trans hBa (ltry H).
have hvb : vb \is a fin_num.
  by rewrite (ge0_fin_numE (hJ0 b vb hVb)); exact: le_lt_trans hBb (ltry H).
have hAdd : adde_def va vb by rewrite -(fineK hva) -(fineK hvb).
pose beta := 2*r*L^+j.
have hbeta : 0 <= beta := mulr_ge0 (mulr_ge0 (@ler0n R 2) (ltW hr)) hLJ.
have hBE : (0 <= beta%:E)%E by rewrite lee_fin.
pose volume := alpha*r^+n.
pose volume_rho := alpha*rho^+n.
have hV0 : 0 < volume by rewrite /volume mulr_gt0 // exprn_gt0.
have hW0 : 0 < volume_rho by rewrite /volume_rho mulr_gt0 // exprn_gt0.
have hLebV : Leb (B c r) = volume%:E.
  exact: (@euclidean_closed_ball_normalized_volume R n c r (ltW hr)).
have hLebReg : @is_borel_regular_measure R YT Leb :=
  @radon_borel_regular R YT Leb hLeb
    (@euclidean_radon_norm_presentation R n Leb hLeb (@euclidean_lebesgue_radon R n)).
have hMeas := @borel_regular_borel_measurable R YT Leb hLeb hLebReg (B c r)
  (@closed_borel_set YT _ (@metric_closed_ball_closed R YT c r)).
have hMuFin : (mu setT < +oo)%E.
  pose BT := @current_boundary R h2 N (k+j) U hU T.
  pose hBT := @normal_current_boundary R h2 N U hU (k+j) T hTN.1.
  pose hTM := (@normal_current_is_flat_finite_mass R h2 N m U hU T hTN.1).2.
  pose hBTM := (@normal_current_is_flat_finite_mass R h2 N (k+j) U hU BT hBT).2.
  rewrite /slice_holder_normal_variation /measure_pushforward preimage_setT.
  change ((@NormalisedCurrent.measure R h2 N m U hU T
    (@current_finite_mass_representation R h2 N m U hU T hTM) setT +
    @NormalisedCurrent.measure R h2 N (k+j) U hU BT
    (@current_finite_mass_representation R h2 N (k+j) U hU BT hBTM) setT) < +oo)%E.
  rewrite -!current_represented_mass_total; exact: lte_add_pinfty hTM hBTM.
have hTime y z w : partial_function_graph (J y) z w ->
    is_measure_subset_integral L1 I (partial_function_total (F y z)) w.
  exact: ((@parameterized_integral_specification R YT ST L1
    (fun z0 => partial_function_zero_extension 0%E I (partial_function_total (F y z0))) z w).1).
have hTimeFin y z w : partial_function_graph (J y) z w -> (w < +oo)%E.
  move=> hw; apply: le_lt_trans _ hMuFin.
  have hIM : measure_measurable L1 I := @lebesgue_scalar_segment_measurable R 0 1.
  have hConst := @measure_nonnegative_constant_subset_integral R ST L1
    I (mu setT) hL1 hIM (measure_nonnegative hm setT).
  have hUnit : L1 I = 1%E.
    by rewrite (@lebesgue_scalar_segment R 0 1 ler01) subr0.
  rewrite hUnit mule1 in hConst.
  apply: (measure_integral_monotone hL1 (@hTime y z w hw) hConst).
  apply: (measure_almost_everywhere_mono hL1 _ (measure_almost_everywhere_true hL1))=> t _.
  case: (pselect (I t))=> ht.
  - exists (F y z t),(mu setT); split; first by rewrite partial_function_zero_extension_on.
    split; first by rewrite partial_function_zero_extension_on.
    change (mu (B (y+t*:(z-y))%R rho) <= mu setT)%E.
    exact: (@measure_mono R YT mu hm _ _ (subsetT _)).
  exists 0%E,0%E; split; first by rewrite partial_function_zero_extension_off.
  by split; first rewrite partial_function_zero_extension_off.
pose cost := UBound a b a rho.
have hPoint z u v : B c r z -> partial_function_graph (J a) z u ->
    partial_function_graph (J b) z v -> (cost <= beta%:E*(u+v))%E.
  move=> hz hu hv.
  have hu0 := hTime0 a z u hu.
  have hv0 := hTime0 b z v hv.
  have huFin := hTimeFin a z u hu.
  have hvFin := hTimeFin b z v hv.
  have hCa := @hTranslate a a z rho u (@hTime a z u hu).
  have hCb := @hTranslate a b z rho v (@hTime b z v hv).
  have [_ hDa] := @slice_holder_ball_segment R n a z c r 0 ha hz (lexx _) ler01.
  have [_ hDb] := @slice_holder_ball_segment R n b z c r 0 hb hz (lexx _) ler01.
  have hWeight (x : YT) : NY (z-x) <= 2*r -> ((NY (z-x)*L^+j)%:E <= beta%:E)%E.
    move=> hx; rewrite lee_fin /beta.
    exact: (ler_wpM2r hLJ hx).
  have hWa := hWeight a hDa.
  have hWb := hWeight b hDb.
  have hX := le_trans hCa (lee_wpmul2r hu0 hWa).
  have hY := le_trans hCb (lee_wpmul2r hv0 hWb).
  have hBelow (w : \bar R) : (w < +oo)%E -> (0 <= w)%E -> (beta%:E*w < +oo)%E.
    move=> hwf hw0.
    have hNum : w \is a fin_num by rewrite (ge0_fin_numE hw0).
    by rewrite -(fineK hNum) -EFinM ltry.
  have hT := hFibres.
  have hTb := @slice_integral_holder_translate_almost R n [set y : YT | IFlat (Slice y)] (b-a) hT.
  have hTz := @slice_integral_holder_translate_almost R n [set y : YT | IFlat (Slice y)] (z-a) hT.
  have hTriangle : measure_almost_everywhere Leb [set y : YT |
      (Gauge (Slice (y+(a-a))-Slice (y+(b-a)))%R <=
        Gauge (Slice (y+(z-a))-Slice (y+(a-a)))%R +
        Gauge (Slice (y+(z-a))-Slice (y+(b-a)))%R)%E].
    apply: (measure_almost_everywhere_mono hLeb _
      (measure_almost_everywhere_and hLeb hT (measure_almost_everywhere_and hLeb hTb hTz))).
    move=> y [hy [hby hzy]].
    have hEqY : y+(a-a) = y by rewrite subrr addr0.
    have hAy : IFlat (Slice (y+(a-a))) := eq_ind_r (fun w : YT => IFlat (Slice w)) hy hEqY.
    exact (@slice_integral_gauge_triangle R h2 N k U hU K
      (Slice (y+(a-a))) (Slice (y+(b-a))) (Slice (y+(z-a))) hAy hby hzy).
  have hMain := @slice_time_subset_upper_add_bound R YT Leb hLeb (B a rho)
    (fun y : YT => Gauge (Slice (y+(a-a))-Slice (y+(b-a))))
    (fun y : YT => Gauge (Slice (y+(z-a))-Slice (y+(a-a))))
    (fun y : YT => Gauge (Slice (y+(z-a))-Slice (y+(b-a))))
    (beta%:E*u)%E (beta%:E*v)%E
    (fun _ => @slice_integral_gauge_nonnegative R h2 N k U hU K _)
    (fun _ => @slice_integral_gauge_nonnegative R h2 N k U hU K _)
    (@hBelow u huFin hu0) (@hBelow v hvFin hv0)
    hTriangle hX hY.
  rewrite (ge0_muleDr _ hu0 hv0).
  exact: hMain.
have hMean p : 0 <= p -> (p%:E <= cost)%E -> p <= (2*beta*H)/volume.
  move=> hp hP.
  have hInt := @slice_holder_constant_from_average R YT Leb hLeb (B c r)
    (J a) (J b) va vb beta p hMeas hAdd hbeta hp hVa hVb
    (fun z u v hz hu hv => le_trans hP (@hPoint z u v hz hu hv)).
  have hNum : (p%:E * volume%:E <= beta%:E*(H%:E+H%:E))%E.
    rewrite -hLebV; exact: le_trans hInt (lee_wpmul2l hBE (leeD hBa hBb)).
  have hNumR : p*volume <= 2*beta*H.
    have -> : 2*beta*H = beta*(H+H) by ring.
    by move: hNum; rewrite -!EFinD -!EFinM lee_fin.
  by rewrite (ler_pdivlMr _ _ hV0).
have hLebW : Leb (B a rho) = volume_rho%:E.
  exact: (@euclidean_closed_ball_normalized_volume R n a rho (ltW hRho)).
have hNormalization : (2*beta*H)/volume = modulus a b * volume_rho.
  have hN := @slice_holder_ball_normalization R j alpha d rho gamma delta (L^+j)
    hAlpha hd hRho hDelta.
  change ((2*beta*H)/volume/volume_rho=modulus a b) in hN.
  have h := congr1 (fun t : R => t*volume_rho) hN.
  by rewrite divfK ?gt_eqF in h.
rewrite hLebW -EFinM -hNormalization.
apply/lee_addgt0Pr=> e he.
rewrite -EFinD.
case: (leP cost (((2*beta*H)/volume+e)%:E))=> // hBad.
have hNonneg : 0 <= (2*beta*H)/volume+e.
  rewrite hNormalization; exact: addr_ge0 (mulr_ge0 (hMod a b) (ltW hW0)) (ltW he).
have h := hMean _ hNonneg (ltW hBad).
have hStrict : (2*beta*H)/volume < (2*beta*H)/volume+e by rewrite ltrDl.
by move: hStrict; rewrite ltNge h.
Qed.
End SliceIntegralHolderAverage.
