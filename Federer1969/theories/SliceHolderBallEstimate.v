(** Federer (1969), 4.3.10, pp. 447–448: the two midpoint
    ball estimates give a single bound on the difference
    of the quotients, uniform for small positive radii. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentPointEvaluation CurrentDegreeTransport NormalCurrentsUP
  CurrentFlatNorm CurrentFlatDualSeminormBasic CurrentFlatDualSeminormSealed
  CurrentFlatFormSeminormLaws ExtendedSupremumUP
  FlatCurrentsUP LipschitzUP LipschitzBasic MetricClosedBalls RealPower
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanRadonNormPresentation EuclideanLebesgueCompactInner RealMetricBackground LebesgueScalarMeasure
  MeasureUP MeasureBasic BorelRegularMeasureUP RadonBorelRegularity TopologicalBorel
  MeasureIntegralUP MeasureSubsetIntegral ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension ParameterizedIntegral
  MapSliceBallForm MapSliceCurrent MapSliceDefinition MapSliceContinuity
  SliceTimeDegreeTransport SliceHolderNormalVariation SliceHolderTranslatedEstimate
  SliceHolderAveragedTime SliceHolderBallGeometry SliceHolderMidpointBalls
  SliceHolderConstantAverage SliceHolderBallNormalization SliceHolderMovingBallFubini.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderBallEstimate.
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
Local Notation FK := (@current_flat_norm R h2 N k U hU K).
Local Notation Tr a b e := (@current_degree_transport R h2 N U hU a b e).
Local Notation eBook := (esym (addnS k j)).

Local Lemma slice_holder_test_triangle phi (A B P : C k) :
  `|E (A-B) phi| <= `|E (P-A) phi| + `|E (P-B) phi|.
Proof.
have e : A-B = (P-B)-(P-A).
  by rewrite opprB [(P-B)+(A-P)]addrC addrA subrK.
pose ev := hom_as_linear (@current_point_evaluation R h2 N k U hU phi).
rewrite e.
change (`|ev ((P-B)-(P-A))| <= `|ev (P-A)| + `|ev (P-B)|).
rewrite linearB [`|ev (P-A)| + `|ev (P-B)|]addrC.
exact: (ler_normB (ev (P-B)) (ev (P-A))).
Qed.

Variable T : C m.
Hypothesis hTN : @normal_currents_supported_in R h2 N U hU m K T.
Let TBook := Tr m (k+n) eBook T.
Let hTF : @is_flat_current R h2 N (k+n) U hU TBook :=
  ex_intro _ K (@slice_time_flat_transport_supported R h2 N U hU m (k+n) eBook K T
    (@map_slice_normal_flat R h2 N U hU m K T hTN)).
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Variable L : R.
Hypothesis hLeast : @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) f L.
Local Notation mu := (@slice_holder_normal_variation R h2 N n (k+j) U hU T hTN.1 f).
Local Notation contract a rho := (@map_slice_form_contraction R h2 N n k U hU
  f hf TBook hTF (@map_slice_ball_form R h2 n a rho)).
Local Notation quotient a rho := (@map_slice_ball_quotient R h2 N n k U hU f hf TBook hTF a rho).
Variable V : set YT.
Variables gamma delta : R.
Hypotheses (hGamma : 0 <= gamma) (hDelta : 0 < delta).
Hypothesis hGrowth : forall y s, 0 < s -> B y s `<=` V ->
  (mu (B y s) <= (alpha * gamma * real_power s (n%:R-1+delta))%:E)%E.
Local Notation modulus a b := (L^+j * real_power 2 (2-delta) * gamma / delta * real_power (NY (a-b)) delta).

(** Source for [slice_holder_ball_estimate]: add the two
    inequalities of Federer 4.3.10, pp. 447–448, with
    a and b alternately the distinguished endpoint.
    Divide by the two actual Lebesgue ball volumes. *)
Theorem slice_holder_ball_estimate (a b : YT) (rho : R) :
  0 < rho -> B (2^-1 *: (a+b)) (NY (a-b)/2+rho) `<=` V ->
  (FK (quotient a rho-quotient b rho) <= (modulus a b)%:E)%E.
Proof.
move=> hRho hWindow.
have hL := (least_metric_lipschitz_bound hLeast).1.
have hLJ := exprn_ge0 j hL.
have hAlpha := (euclidean_unit_ball_volumeE R n).2.
have hInvDelta : 0 <= delta^-1 by rewrite invr_ge0; exact: ltW hDelta.
have hCoeff : 0 <= L^+j * real_power 2 (2-delta) * gamma / delta :=
  mulr_ge0 (mulr_ge0 (mulr_ge0 hLJ (real_power_nonnegative _ _)) hGamma) hInvDelta.
have hMod (x y : YT) : 0 <= modulus x y.
  exact: mulr_ge0 hCoeff (real_power_nonnegative _ _).
case: (pselect (a=b))=> [->|hab].
  have hZero := @hMod b b.
  rewrite subrr current_flat_norm_zero.
  change (((0:R)%:E <= (modulus b b)%:E)%E).
  by rewrite lee_fin.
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
  by rewrite (ge0_fin_numE (@hJ0 a va hVa)); exact: le_lt_trans hBa (ltry H).
have hvb : vb \is a fin_num.
  by rewrite (ge0_fin_numE (@hJ0 b vb hVb)); exact: le_lt_trans hBb (ltry H).
have hAdd : adde_def va vb by rewrite -(fineK hva) -(fineK hvb).
pose beta := 2*r*L^+j.
have hTwo0 : 0 <= (2:R) by rewrite ler0n.
have hbeta : 0 <= beta := mulr_ge0 (mulr_ge0 hTwo0 (ltW hr)) hLJ.
have hBE : (0 <= beta%:E)%E by rewrite lee_fin.
pose volume := alpha*r^+n.
pose volume_rho := alpha*rho^+n.
have hV0 : 0 < volume := mulr_gt0 hAlpha (exprn_gt0 n hr).
have hW0 : 0 < volume_rho := mulr_gt0 hAlpha (exprn_gt0 n hRho).
have hInvV : 0 <= volume_rho^-1 by rewrite invr_ge0; exact: ltW hW0.
have hLebV : Leb (B c r) = volume%:E.
  exact: (@euclidean_closed_ball_normalized_volume R n c r (ltW hr)).
have hLebReg := (@slice_holder_norm_borel_regular R n Leb hLeb).1
  (@euclidean_lebesgue_borel_regular R n).
have hMeas := @borel_regular_borel_measurable R YT Leb hLeb hLebReg (B c r)
  (closed_borel_set (@metric_closed_ball_closed R YT c r)).
have hMean phi : Q phi <= 1 ->
    `|E (contract a rho-contract b rho) phi| <= (2*beta*H)/volume.
  move=> hPhi.
  pose p := `|E (contract a rho-contract b rho) phi|.
  have hp0 : 0 <= p := normr_ge0 _.
  have hPoint z u v : B c r z -> partial_function_graph (J a) z u ->
      partial_function_graph (J b) z v -> (p%:E <= beta%:E*(u+v))%E.
    move=> hz hu hv.
    have hu0 := @hTime0 a z u hu.
    have hv0 := @hTime0 b z v hv.
    rewrite /J parameterized_integral_specification in hu.
    rewrite /J parameterized_integral_specification in hv.
    have hCa := @slice_holder_translated_contraction_bound R h2 N j k U hU K T hTN
      f hf L hLeast a z rho u hu.
    have hCb := @slice_holder_translated_contraction_bound R h2 N j k U hU K T hTN
      f hf L hLeast b z rho v hv.
    have [_ hDa] := @slice_holder_ball_segment R n a z c r 0 ha hz (lexx _) ler01.
    have [_ hDb] := @slice_holder_ball_segment R n b z c r 0 hb hz (lexx _) ler01.
    have hWeight (x : YT) : NY (z-x) <= 2*r -> ((NY (z-x)*L^+j)%:E <= beta%:E)%E.
      move=> hx; rewrite lee_fin /beta.
      exact: (ler_wpM2r hLJ hx).
    have hWa := hWeight a hDa.
    have hWb := hWeight b hDb.
    have hAbs (S : C k) : (`|E S phi|%:E <= FK S)%E :=
      @current_flat_dual_unit_absolute R h2 N k U hU K (E S) phi hPhi.
    have hX : (`|E (contract z rho-contract a rho) phi|%:E <= beta%:E*u)%E.
      exact: (le_trans (hAbs (contract z rho-contract a rho))
        (le_trans hCa (lee_wpmul2r hu0 hWa))).
    have hY : (`|E (contract z rho-contract b rho) phi|%:E <= beta%:E*v)%E.
      exact: (le_trans (hAbs (contract z rho-contract b rho))
        (le_trans hCb (lee_wpmul2r hv0 hWb))).
    have hTri : p <= `|E (contract z rho-contract a rho) phi|+
        `|E (contract z rho-contract b rho) phi|.
      exact: (slice_holder_test_triangle phi (contract a rho) (contract b rho) (contract z rho)).
    apply: le_trans (ltac:(by rewrite -EFinD lee_fin; exact: hTri) :
      (p%:E <= `|E (contract z rho-contract a rho) phi|%:E+
        `|E (contract z rho-contract b rho) phi|%:E)%E) _.
    rewrite (ge0_muleDr _ hu0 hv0).
    exact: (leeD hX hY).
  have hInt := @slice_holder_constant_from_average R YT Leb hLeb (B c r)
    (J a) (J b) va vb beta p hMeas hAdd hbeta hp0 hVa hVb hPoint.
  have hNum : (p%:E * volume%:E <= beta%:E*(H%:E+H%:E))%E.
    rewrite -hLebV; exact: le_trans hInt (lee_wpmul2l hBE (leeD hBa hBb)).
  have hNumR : p*volume <= 2*beta*H.
    have -> : 2*beta*H = beta*(H+H) by ring.
    by move: hNum; rewrite -!EFinD -!EFinM lee_fin.
  by rewrite (ler_pdivlMr _ _ hV0).
rewrite /current_flat_norm.
apply: (extended_supremum_least (@CurrentFlatDualSeminorm.laws R h2 N k U hU K
  (E (quotient a rho-quotient b rho))))=> v [phi [hPhi <-]].
rewrite lee_fin.
apply: le_trans (ler_norm _) _.
rewrite /map_slice_ball_quotient -scalerBr current_value_scale normrM
  (ger0_norm hInvV).
have hNorm := @slice_holder_ball_normalization R j alpha d rho gamma delta (L^+j)
  hAlpha hd hRho hDelta.
change ((2*beta*H)/volume/volume_rho = modulus a b) in hNorm.
rewrite -hNorm.
change (volume_rho^-1 * `|E (contract a rho-contract b rho) phi| <= ((2*beta*H)/volume)/volume_rho).
rewrite [volume_rho^-1 * _]mulrC.
exact: (ler_wpM2r hInvV (hMean phi hPhi)).
Qed.
End SliceHolderBallEstimate.
