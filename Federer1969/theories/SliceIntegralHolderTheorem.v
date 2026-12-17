(** Federer (1969), 4.3.11, p. 448: the integral-flat sharpening of
    4.3.10, pp. 447–448, with the original compact index and constant. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentDegreeTransport CurrentDegreeTransportIdentity CurrentFlatNorm
  NormalCurrentsUP FlatCurrentsUP RectifiableCurrentApproximationUP
  LipschitzUP LipschitzBasic MetricClosedBalls MetricOpenShrinking RealPower
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanNoncenteredVitali
  MeasureUP MeasureBasic MeasureRestriction MeasureAbsoluteContinuity MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic
  MapSliceDefinition MapSliceContinuity SlicePropertiesFlat
  SliceTimeDegreeTransport SliceHolderNormalVariation
  SliceHolderMidpointBalls SliceHolderTheorem InnerMetric InnerNormDifferential
  RealPowerContinuity CenteredBallRelations EuclideanApproximateContext
  EuclideanClosedBallVolume MeasureAlmostUP MeasureAlmostBasic
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentGroupSpaces
  AdditiveSubgroupRepresentationUP IntegralFlatCurrentMetric SliceIntegralGauge
  SliceIntegralHolderAverage SliceIntegralHolderDensity SliceIntegralHolderDense
  SliceIntegralHolderMetricExtension SliceIntegralHolderGeometry
  SliceIntegralExactSlices SliceIntegralHolderTranslate
  SliceEmptyTarget.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralHolderTheorem.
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
Local Notation B y r := (@metric_closed_ball R [the metricType R of YT] y r).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation alpha := (euclidean_unit_ball_volume R n).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation FK := (@current_flat_norm R h2 N k U hU K).
Local Notation Gauge := (@slice_integral_gauge R h2 N k U hU K).
Local Notation IFlat := (@is_integral_flat_current_supported_in R h2 N U hU k K).
Local Notation G := (@integral_flat_current_metric R h2 N k U hU K).
Local Notation inc := (@integral_flat_current_inclusion R h2 N k U hU K).
Local Notation hG := (@integral_flat_current_group_laws R h2 N k U hU K).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation YM := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation eBook := (esym (addnS k j)).
Local Notation Tr a b e := (@current_degree_transport R h2 N U hU a b e).
Variable T : C m.
Hypothesis hTI : @is_integral_current_supported_in R h2 N U hU m K T.
Let hTN := @integral_current_normal_supported R h2 N U hU K m T hTI.
Local Notation TBook := (@current_degree_transport R h2 N U hU m (k+n) eBook T).
Let hTK := @slice_time_flat_transport_supported R h2 N U hU m (k+n) eBook K T
  (@map_slice_normal_flat R h2 N U hU m K T hTN).
Let hTF : @is_flat_current R h2 N (k+n) U hU TBook := ex_intro _ K hTK.
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Variable L : R.
Hypothesis hLeast : @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) f L.
Local Notation mu := (@slice_holder_normal_variation R h2 N n (k+j) U hU T hTN.1 f).
Local Notation quotient := (@map_slice_ball_quotient R h2 N n k U hU f hf TBook hTF).
Local Notation slice := (@map_slice R h2 N n k U hU f hf TBook hTF).
Local Notation at_slice y A := (@is_map_slice_at R h2 N n k U hU f hf TBook hTF y A).
Local Notation Flat := (@is_flat_current_supported_in R h2 N k U hU K).
Variable V : set YT.
Hypothesis hV : open V.
Variables gamma delta : R.
Local Notation beta := (L^+j * real_power 2 (2-delta) * gamma / delta).
Local Notation mid a b := ((2:R)^-1 *: (a+b)).
Local Notation radius a b := (NY (a-b)/2).
Local Notation modulus a b := (beta * real_power (NY (a-b)) delta).

(** Source for [slice_integral_holder_fibres]: the same-index
    rectifiable result of 4.3.6, p. 443, as used in 4.3.11, p. 448. *)
Lemma slice_integral_holder_fibres :
  measure_almost_everywhere Leb [set y : YT | IFlat (slice y)].
Proof.
have hTr a b (e0 : a=b) (Q : C a) :
    @is_rectifiable_current_supported_in R h2 N a U hU K Q ->
    @is_rectifiable_current_supported_in R h2 N b U hU K (Tr a b e0 Q).
  by case: b / e0; rewrite current_degree_transport_identity.
have hTR := @hTr m _ eBook T (integral_current_is_rectifiable_supported hTI).
have hAE := @slice_rectifiable_exact_index R h2 N n k U hU f hf K L hLeast TBook hTF hTR.
by apply: (measure_almost_everywhere_mono hLeb _ hAE)=> y [_ hy];
  exact: rectifiable_current_is_integral_flat_supported hy.
Qed.

(** Source for [federer_4_3_11_integral_holder]: the integral-flat
    replacement in 4.3.11, p. 448, retains the hypotheses, all-level
    conclusion and coefficient of 4.3.10, pp. 447–448. *)
Theorem federer_4_3_11_integral_holder :
  0 < delta -> delta <= 1 ->
  (forall y s, 0 < s -> B y s `<=` V ->
    (mu (B y s) <= (alpha * gamma * real_power s (n%:R-1+delta))%:E)%E) ->
  is_absolutely_continuous_measure (measure_restrict mu V) Leb ->
  (forall y : YT, V y -> at_slice y (slice y) /\ IFlat (slice y)) /\
  (forall a b : YT, B (mid a b) (radius a b) `<=` V ->
    (Gauge (slice a-slice b)%R <= (modulus a b)%:E)%E).
Proof.
move=> hd hD1 hGrowth hAC.
have hOrdinary := @federer_4_3_10 R h2 N j k U hU K T hTN f hf L hLeast V hV
  gamma delta hd hD1 hGrowth hAC.
case: (pselect (exists y : YT, V y))=> [[y0 hy0]|hEmpty]; last first.
  split.
  - by move=> y hy; exfalso; apply: hEmpty; exists y.
  move=> a b hBall; exfalso; apply: hEmpty; exists a; apply: hBall.
  exact: (@slice_holder_midpoint_ball_endpoints R n a b).1.
have hL := (least_metric_lipschitz_bound hLeast).1.
have hm := (@slice_holder_normal_variation_laws R h2 N n (k+j) U hU T hTN.1 f hf K hTN.2).1.
have hGamma : 0 <= gamma.
  have [r [hr hR]] := @metric_open_contains_closed_ball R YT V y0 hV hy0.
  have h := le_trans (measure_nonnegative hm _) (hGrowth y0 r hr hR).
  have hA := (euclidean_unit_ball_volumeE R n).2.
  have hp := real_power_strictly_positive (n%:R-1+delta) hr.
  rewrite lee_fin in h.
  have h' : 0 * real_power r (n%:R-1+delta) <= (alpha*gamma) * real_power r (n%:R-1+delta) by rewrite mul0r.
  rewrite (ler_pM2r hp) in h'.
  have h'' : alpha*0 <= alpha*gamma by rewrite mulr0.
  by rewrite (ler_pM2l hA) in h''.
have hBeta : 0 <= beta.
  apply: mulr_ge0 _ _.
  - exact: mulr_ge0 (mulr_ge0 (exprn_ge0 j hL) (real_power_nonnegative _ _)) hGamma.
  - by rewrite invr_ge0; exact: ltW hd.
have hAE := slice_integral_holder_fibres.
have hTr := @slice_integral_holder_translate_upper_bound R h2 N j k U hU K T hTI f hf L hLeast.
pose P (a b : YT) := B (mid a b) (radius a b) `<=` V ->
  (Gauge (slice a-slice b)%R <= (modulus a b)%:E)%E.
have hShift (d : Y) : measure_almost_everywhere Leb [set a : YT | P a (a+d)].
  pose W := [set a : YM | B (mid a (a+d)) (radius a (a+d)) `<=` V].
  pose u (a : YM) := Gauge (slice a-slice (a+d)).
  pose C := beta * real_power (NY d) delta.
  have hC : 0 <= C := mulr_ge0 hBeta (real_power_nonnegative _ _).
  have hSize (a : YM) : modulus a (a+d) = C.
    by rewrite /C opprD addrA subrr add0r (real_seminorm_negate hNY.1).
  have hDisplacement (a : YM) : a+d-a = d by rewrite [a+d]addrC addrK.
  have hCost (a : YM) :
      (fun y : YT => Gauge (slice (y+(a-a))-slice (y+(a+d-a)))) = u.
    apply: funext=> y.
    have eA : y+(a-a)=y by rewrite subrr addr0.
    have eB : y+(a+d-a)=y+d by rewrite hDisplacement.
    by rewrite eA eB.
  have hAverage a : W a -> exists s : R, 0 < s /\ forall r, 0 < r < s ->
      (measure_subset_upper_integral Leb (metric_closed_ball a r)
        (partial_function_total u) <= C%:E * Leb (metric_closed_ball a r))%E.
    move=> ha.
    have hRad : 0 <= radius a (a+d) :=
      divr_ge0 (real_seminorm_nonnegative hNY.1 (a-(a+d))) (@ler0n R 2).
    have [s [hs hS]] := @slice_holder_midpoint_ball_margin R n V (mid a (a+d))
      (radius a (a+d)) hV hRad ha.
    exists s; split=> // r /andP [hr hSmall].
    have h := @slice_integral_holder_average R h2 N j k U hU K T hTI f hf L hLeast
      V gamma delta hGamma hd hGrowth hAE hTr a (a+d) r hr (hS r (ltW hr) hSmall).
    by rewrite hCost hSize in h.
  have hMeasure a r : 0 < r ->
      (0 < Leb (metric_closed_ball a r) /\ Leb (metric_closed_ball a r) < +oo)%E.
    move=> hr; split; first exact: (@euclidean_closed_ball_positive R n a r hr).
    by rewrite (@euclidean_closed_ball_normalized_volume R n a r (ltW hr)) ltry.
  have h := @slice_integral_holder_almost_of_ball_upper R YM Leb
    (@euclidean_approximate_context R n) W u (fun _ => @slice_integral_gauge_nonnegative R h2 N k U hU K _)
    C hC hMeasure hAverage.
  by apply: (measure_almost_everywhere_mono hLeb _ h)=> a ha hBall; rewrite hSize; exact: (ha hBall).
have [D [hDense [hIDs hBound]]] := @slice_integral_holder_dense_pairs R n _ P hAE hShift.
have hExtend := @slice_integral_holder_metric_extension R h2 N n k U hU K slice D V
  hDense hV hIDs beta delta hBeta hd hOrdinary.2 hBound.
split.
- move=> y hy; split; first exact: (hOrdinary.1 y hy).1.
  have [v [hv _]] := @hExtend y hy.
  rewrite -hv; exact: additive_subgroup_representation_member hG v.
move=> a b hBall.
have [ha hb] := @slice_holder_midpoint_ball_endpoints R n a b.
have [v [hv hVnear]] := @hExtend a (hBall a ha).
have [w [hw hWnear]] := @hExtend b (hBall b hb).
rewrite -hv -hw (@slice_integral_gauge_distance R h2 N k U hU K v w) lee_fin.
apply/ler_addgt0Pr=> e he.
have he3 : 0 < e/3 by rewrite divr_gt0 // ltr0n.
have hRad : 0 <= radius a b := divr_ge0 (real_seminorm_nonnegative hNY.1 (a-b)) (@ler0n R 2).
have [s [hs hS]] := @slice_holder_midpoint_ball_margin R n V (mid a b) (radius a b) hV hRad hBall.
have hBeta1 : 0 < beta+1 := ltr_wpDl hBeta ltr01.
pose ePow := (e/3)/(beta+1).
have hePow : 0 < ePow := divr_gt0 he3 hBeta1.
have [q hq hQ] := @real_power_local_bound R (NY (a-b)) delta ePow
  (real_seminorm_nonnegative hNY.1 _) hd hePow.
pose eta := Num.min e (Num.min s q)/3.
have hMin : 0 < Num.min e (Num.min s q).
  change (is_true (0 < Num.min e (Num.min s q))); by rewrite !lt_min he hs hq.
have hEta : 0 < eta by rewrite /eta divr_gt0 ?ltr0n.
have hInv3 : 0 < (3:R)^-1 by rewrite invr_gt0 ltr0n.
have hE : eta <= e/3.
  by rewrite /eta (ler_pM2r hInv3) ge_min lexx.
have hThird s0 : 0 < s0 -> eta <= s0/3 -> eta+eta < s0.
  move=> hs0 hle; apply: le_lt_trans (lerD hle hle) _.
  have h3 : s0*3 = s0+(s0+s0) by ring.
  by rewrite -mulrDl ltr_pdivrMr ?ltr0n // h3 ltrDr.
have hES : eta+eta < s.
  apply: hThird hs _.
  by rewrite /eta (ler_pM2r hInv3) !ge_min lexx ?orbT.
have hEQ : eta+eta < q.
  apply: hThird hq _.
  by rewrite /eta (ler_pM2r hInv3) !ge_min lexx !orbT.
have [a' [v' [ha' hv' hA hMv]]] := @hVnear eta hEta.
have [b' [w' [hb' hw' hB hMw]]] := @hWnear eta hEta.
have [hPerturb hErr] := @slice_integral_holder_midpoint_perturbation R n a b a' b' eta hEta hA hB.
have hWindow := @hS (eta+eta) (addr_ge0 (ltW hEta) (ltW hEta)) hES.
have hMid : B (mid a' b') (radius a' b') `<=` V.
  apply: subset_trans hPerturb _; by rewrite -addrA.
have hDist := @hBound a' b' ha' hb' hMid.
rewrite -hv' -hw' (@slice_integral_gauge_distance R h2 N k U hU K v' w') lee_fin in hDist.
have hPow := @hQ (NY (a'-b')) (real_seminorm_nonnegative hNY.1 _) (le_lt_trans hErr hEQ).
have hMod : modulus a' b' < modulus a b + e/3.
  pose a0 := real_power (NY (a-b)) delta.
  pose b0 := real_power (NY (a'-b')) delta.
  have h0 := ler_wpM2l hBeta (ler_norm (b0-a0)).
  rewrite distrC in h0.
  have hBeta' : beta <= beta+1 by rewrite lerDl ler01.
  have h1 := ler_wpM2r (normr_ge0 (a0-b0)) hBeta'.
  have hScaled : (beta+1) * `|a0-b0| < (beta+1)*ePow.
    by rewrite (ltr_pM2l hBeta1); exact: hPow.
  have hNZ : beta+1 != 0 by rewrite gt_eqF.
  rewrite [(beta+1)*ePow]mulrC /ePow (divfK hNZ) in hScaled.
  have h := le_lt_trans h0 (le_lt_trans h1 hScaled).
  rewrite mulrBr ltrBlDl in h.
  exact: h.
have hTri := @metric_triangle R G v v' w.
have hTri' := @metric_triangle R G v' w' w.
rewrite (@metric_sym R G w' w) in hTri'.
have hTotal : mdist v w <= mdist v v' + (mdist v' w' + mdist w w') :=
  le_trans hTri (lerD (lexx _) hTri').
change (mdist v w <= modulus a b+e).
refine (le_trans hTotal _).
have hA3 := lt_le_trans hMv hE.
have hB3 := lt_le_trans hMw hE.
apply: ltW; apply: lt_le_trans (ltrD hA3 (ltrD (le_lt_trans hDist hMod) hB3)) _.
have hThree : (e/3)*3 = e by rewrite divfK ?pnatr_eq0.
have hBudget : e/3 + (modulus a b + e/3 + e/3) = modulus a b+(e/3)*3 by ring.
by rewrite hBudget hThree.
Qed.
End SliceIntegralHolderTheorem.

(** Source for [federer_4_3_11_empty_target]: the empty target has one
    level of volume one by 2.7.16(1), p. 135. The quotient in 4.3.1,
    p. 437, gives the original current. Both comparisons of 4.3.11,
    p. 448, therefore have zero integral flat difference. *)
Theorem federer_4_3_11_empty_target (R : realType) (h2 : (1+1:R)!=0) N k
    (U : set (R_n R N))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R N)) U x)
    (K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R N)) U)
    (T : @current_space R h2 N U hU (k+0)) (hT : @is_flat_current R h2 N (k+0) U hU T)
    (hI : @is_integral_current_supported_in R h2 N U hU (k+0) K T)
    (f g : R_n R N -> R_n R 0)
    (hf : @is_locally_metric_lipschitz R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R N)))
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 0))) U f)
    (hg : @is_locally_metric_lipschitz R
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R N)))
      (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R 0))) U g)
    (a b : R_n R 0) :
  let A := @map_slice R h2 N 0 k U hU f hf T hT a in
  let B := @map_slice R h2 N 0 k U hU g hg T hT b in
  @is_map_slice_at R h2 N 0 k U hU f hf T hT a A /\
  @is_integral_flat_current_supported_in R h2 N U hU k K A /\
  @slice_integral_gauge R h2 N k U hU K (A-B) = 0%E.
Proof.
move=> A B.
have hA := @slice_empty_target_at R h2 N k U hU f hf T hT a.
have hB := @slice_empty_target_at R h2 N k U hU g hg T hT b.
rewrite /A /B (map_slice_at_eq hA) (map_slice_at_eq hB) subrr slice_integral_gauge_zero.
split; first exact: hA.
split; last by [].
apply: rectifiable_current_is_integral_flat_supported.
have hTr p q (e : p=q) (Q : @current_space R h2 N U hU p) :
    @is_rectifiable_current_supported_in R h2 N p U hU K Q ->
    @is_rectifiable_current_supported_in R h2 N q U hU K
      (@current_degree_transport R h2 N U hU p q e Q).
  by case: q / e; rewrite current_degree_transport_identity.
exact: (@hTr _ _ (addn0 k) T (integral_current_is_rectifiable_supported hI)).
Qed.
