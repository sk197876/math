(** Federer (1969), 4.3.11, p. 449: the integral conclusion for
    a transverse unweighted slice. Once the interior and boundary
    charts have established bounded normal masses near the level,
    the integral-flat estimate on p. 448 identifies the limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  SmoothCompactSet LipschitzUP LipschitzNeighbourhoodRetractUP
  CurrentSpaces CurrentDegreeTransport CurrentDegreeTransportIdentity NormalCurrentsUP
  CurrentBoundary IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentGroupSpaces
  AdditiveSubgroupRepresentationUP IntegralFlatCurrentMetric FlatCurrentsUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureAbsoluteContinuity MeasureRestriction
  EuclideanLebesgueDimensions EuclideanBallVolume MetricClosedBalls MetricOpenShrinking
  RealPower RealPowerContinuity MapSliceDefinition MapSliceContinuity SlicePropertiesFlat
  SliceIntegralClasses SliceTimeDegreeTransport SliceHolderNormalVariation SliceHolderMidpointBalls
  SliceIntegralGauge SliceIntegralHolderTheorem SliceTransverseIntegralClosure.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IntegralFibre.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N j k : nat.
Local Notation n := (j.+1).
Local Notation m := (k+j).+1.
Local Notation p := (k+n)%N.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation U := (@setT X).
Local Notation hU := (fun x : X=>fun _ : True=>@norm_full_domain_interior R X (NX N) x).
Local Notation Index := (smooth_compact_set (hNX N) U).
Local Notation C a := (@current_space R h2 N U hU a).
Local Notation I a J := (@is_integral_current_supported_in R h2 N U hU a J).
Local Notation Nm := (@current_normal_mass R h2 N U hU k).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Variable K : Index.
Hypothesis hRet : @is_metric_lipschitz_neighbourhood_retract R (XT N) U (smooth_compact_carrier K).
Local Notation IF := (@is_integral_flat_current_supported_in R h2 N U hU k K).
Local Notation G := (@integral_flat_current_metric R h2 N k U hU K).
Local Notation cv := (@integral_flat_current_inclusion R h2 N k U hU K).
Local Notation hG := (@integral_flat_current_group_laws R h2 N k U hU K).
Local Notation Gauge := (@slice_integral_gauge R h2 N k U hU K).
Variable T : C m.
Hypothesis hTI : I m K T.
Let hTN := @integral_current_normal_supported R h2 N U hU K m T hTI.
Local Notation Tr a b e := (@current_degree_transport R h2 N U hU a b e).
Local Notation eBook := (esym (addnS k j)).
Local Notation TBook := (Tr m p eBook T).
Let hTK := @slice_time_flat_transport_supported R h2 N U hU m p eBook K T
  (@map_slice_normal_flat R h2 N U hU m K T hTN).
Let hTF : @is_flat_current R h2 N p U hU TBook := ex_intro _ K hTK.
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R (XT N) (XT n) U f.
Variable L : R.
Hypothesis hLeast : @is_least_metric_lipschitz_constant R (XT N) (XT n) (smooth_compact_carrier K) f L.
Local Notation mu := (@slice_holder_normal_variation R h2 N n (k+j) U hU T hTN.1 f).
Local Notation S := (@map_slice R h2 N n k U hU f hf TBook hTF).
Local Notation At y := (@is_map_slice_at R h2 N n k U hU f hf TBook hTF y (S y)).
Local Notation B y r := (@metric_closed_ball R [the metricType R of XT n] y r).
Local Notation mid x y := ((2:R)^-1 *: (x+y)).
Local Notation rad x y := (NX n (x-y)/2).
Variable V : set (XT n).
Hypotheses (hV : open V) (z : XT n) (hz : V z).
Variables gamma c : R.
Hypothesis hGrowth : forall y r, 0<r -> B y r `<=` V ->
  (mu (B y r)<=(euclidean_unit_ball_volume R n*gamma*real_power r (n%:R-1+1))%:E)%E.
Hypothesis hAC : is_absolutely_continuous_measure (measure_restrict mu V) Leb.
Hypothesis hMass : measure_almost_everywhere_on Leb V [set y | (Nm (S y)<=c%:E)%E].

(** Source for [slice_transverse_integral_fibre]: the last clause of
    Federer 4.3.11, p. 449, for the integral cut. At almost every
    nearby level use 4.3.6, p. 443, and pass to the integral-flat
    limit using 4.2.17(2), p. 414. *)
Theorem slice_transverse_integral_fibre :
  At z /\ exists J : Index,
    smooth_compact_carrier K `<=` smooth_compact_carrier J /\ I k J (S z) /\ (Nm (S z)<=c%:E)%E.
Proof.
have [hAll hDist] := @federer_4_3_11_integral_holder R h2 N j k U hU K T hTI f hf L hLeast
  V hV gamma 1 ltr01 (lexx 1) hGrowth hAC.
split; first exact: (hAll z hz).1.
pose s (y : XT n) := xget (0:G) [set P : G | cv P=S y].
have eS y : V y -> cv (s y)=S y.
  move=> hy; exact: (@xgetPex G 0 [set P : G | cv P=S y]
    (additive_subgroup_representation_full hG (hAll y hy).2)).
have hTr a b (e0 : a=b) (Q : C a) : I a K Q -> I b K (Tr a b e0 Q).
  by case: b / e0; rewrite current_degree_transport_identity.
have hA := @slice_integral_supported R h2 N n U hU f hf K hRet k TBook hTF
  (@hTr m p eBook T hTI).
have hAOn : measure_almost_everywhere_on Leb V [set y | I k K (S y)].
  apply: (@measure_null_subset R (XT n) Leb hLeb _ _ _ hA)=> y hy; exact: hy.2.
have hBoth := @measure_null_union R (XT n) Leb hLeb _ _ hAOn hMass.
have hAE : measure_almost_everywhere_on Leb V [set y | I k K (cv (s y)) /\ (Nm (cv (s y))<=c%:E)%E].
  apply: (@measure_null_subset R (XT n) Leb hLeb _ _ _ hBoth)=> y [hy hNot].
  case: (pselect (I k K (S y)))=> hI; last by left; split.
  right; split; first exact: hy.
  move=> hM.
  exact: (hNot (@eq_ind_r (C k) (S y) (fun W=>I k K W /\ (Nm W<=c%:E)%E)
    (conj hI hM) (cv (s y)) (@eS y hy))).
have hCont : forall P, nbhs (s z) P -> nbhs z (s @^-1` P).
  move=> P hP.
  have [q hq hQ] := (metricType_numDomainType.nbhs_mdistP (s z) P).1 hP.
  have [r [hr hR]] := @metric_open_contains_closed_ball R (XT n) V z hV hz.
  pose b := L^+j * real_power 2 (2-1) * gamma / 1.
  pose d := Num.min (r/2) (q/(`|b|+1)).
  have hB : 0<`|b|+1 := ltr_wpDl (normr_ge0 _) ltr01.
  have hd : 0<d by rewrite /d lt_min !divr_gt0 // ltr0n.
  apply: (metricType_numDomainType.nbhs_mdistP z _).2.
  exists d=> // y.
  change (is_true (mdist z y<d) -> P (s y)).
  rewrite /d lt_min=> /andP [hYr hYq].
  have hMid := @slice_holder_midpoint_ball_local R n z z y (r/2) 0.
  have hz0 : B z (r/2) z.
    change (is_true (mdist z z <= r/2)); by rewrite mdistxx divr_ge0 ?ler0n // ltW.
  have hy0 : B z (r/2) y := ltW hYr.
  have hVmid : B (mid z y) (rad z y) `<=` V.
    move=> w hw; apply: hR.
    have hw' : B (mid z y) (rad z y+0) w by rewrite addr0.
    have eRad : r/2+r/2+0=r by rewrite addr0 -(splitr r).
    by have h := hMid hz0 hy0 w hw'; rewrite eRad in h.
  have hy := @hVmid y (@slice_holder_midpoint_ball_endpoints R n z y).2.
  have hSize := @hDist z y hVmid.
  have eGauge : Gauge (S z-S y) = (mdist (s z) (s y))%:E.
    exact: (eq_trans (esym (congr1 Gauge
      (congr2 (fun (A B : C k)=>A-B) (@eS z hz) (@eS y hy))))
      (@slice_integral_gauge_distance R h2 N k U hU K (s z) (s y))).
  have hD0 : 0<=NX n (z-y) := real_seminorm_nonnegative (hNX n).1 _.
  have hSize' : mdist (s z) (s y)<=b*mdist z y.
    rewrite real_norm_metric_distanceE /b; move: hSize.
    by rewrite eGauge lee_fin real_power_one_exponent.
  apply: hQ; apply: le_lt_trans hSize' _.
  apply: le_lt_trans (_ : b*mdist z y <= (`|b|+1)*mdist z y) _.
  - have hSmall : b<=`|b|+1 by have := ler_norm b; lra.
    rewrite !real_norm_metric_distanceE.
    exact: (@ler_wpM2r R _ hD0 b (`|b|+1) hSmall).
  by rewrite mulrC -ltr_pdivlMr //; exact: hYq.
have [J [hJK [hI hN]]] := @slice_transverse_integral_closure R h2 N n k K s V hV z hz c hAE hCont.
exists J; split=> //.
exact: (@eq_ind (C k) (cv (s z)) (fun W=>I k J W /\ (Nm W<=c%:E)%E)
  (conj hI hN) (S z) (@eS z hz)).
Qed.
End IntegralFibre.
