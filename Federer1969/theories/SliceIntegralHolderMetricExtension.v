(** Federer (1969), 4.3.10 and 4.3.11, p. 448: extend the
    integral fibres from a dense set in the complete metric of
    4.1.24, p. 382. The ordinary flat limit in 4.1.14, p. 370,
    identifies the current at each level. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  SmoothCompactSet MetricClosedBalls MetricOpenShrinking SeparableClosedCover
  RealPower HolderPowerCutoff NaturalScaledReciprocalTail
  CurrentSpaces CurrentFlatNorm CurrentFlatSequenceLimitUP CurrentFlatSequenceLimits
  IntegralCurrentClassesUP IntegralCurrentGroupSpaces AdditiveSubgroupRepresentationUP
  IntegralFlatCurrentMetric IntegralFlatCurrentComplete SliceIntegralGauge
  SliceHolderMidpointBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralHolderMetricExtension.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n k : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation B y r := (@metric_closed_ball R [the metricType R of YT] y r).
Local Notation mid a b := ((2:R)^-1 *: (a+b)).
Local Notation radius a b := (NY (a-b)/2).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation C := (@current_space R h2 N U hU k).
Local Notation IFlat := (@is_integral_flat_current_supported_in R h2 N U hU k K).
Local Notation G := (@integral_flat_current_metric R h2 N k U hU K).
Local Notation inc := (@integral_flat_current_inclusion R h2 N k U hU K).
Local Notation hG := (@integral_flat_current_group_laws R h2 N k U hU K).
Local Notation FK := (@current_flat_norm R h2 N k U hU K).
Local Notation Gauge := (@slice_integral_gauge R h2 N k U hU K).
Variable S : YT -> C.
Variables D V : set YT.
Hypotheses (hDense : dense D) (hV : open V) (hSD : forall a, D a -> IFlat (S a)).
Variables beta delta : R.
Hypotheses (hBeta : 0 <= beta) (hDelta : 0 < delta).
Local Notation modulus a b := (beta * real_power (NY (a-b)) delta).
Hypothesis hOrdinary : forall a b : YT, B (mid a b) (radius a b) `<=` V ->
  (FK (S a-S b) <= (modulus a b)%:E)%E.
Hypothesis hIntegral : forall a b : YT, D a -> D b -> B (mid a b) (radius a b) `<=` V ->
  (Gauge (S a-S b) <= (modulus a b)%:E)%E.

(** Source for [slice_integral_holder_metric_extension]: the completion
    argument in 4.3.10, p. 448, using the integral distance specified
    by 4.3.11 and its completeness in 4.1.24, p. 382. *)
Theorem slice_integral_holder_metric_extension (y : YT) : V y ->
  exists v : G, inc v = S y /\ forall eps : R, 0 < eps ->
    exists a : YT, exists w : G, [/\ D a, inc w = S a,
      mdist y a < eps & mdist v w < eps].
Proof.
move=> hy.
have [d [hd hD]] := @metric_open_contains_closed_ball R YT V y hV hy.
pose s := d/2.
have hs : 0 < s by rewrite /s divr_gt0 // ltr0n.
have hRegion : B y (s+s) `<=` V by rewrite /s -splitr.
have hPair a b : B y s a -> B y s b -> B (mid a b) (radius a b) `<=` V.
  move=> ha hb w hw; apply: hRegion.
  have h := @slice_holder_midpoint_ball_local R n y a b s 0 ha hb.
  by rewrite !addr0 in h; apply: h.
pose p i := s/(i.+1%:R).
have hp i : 0 < p i by rewrite /p divr_gt0 // ltr0n.
have hpS i : p i <= s.
  rewrite /p ler_pdivrMr ?ltr0n //.
  by rewrite -[s in X in X <= _]mulr1 ler_pM2l // ler1n.
have [z hz] := choice (fun i : nat => metric_dense_point_near hDense y (hp i)).
have hNear i : B y s (z i) := le_trans (ltW (hz i).2) (hpS i).
have hyS : B y s y.
  change (is_true (mdist y y <= s)); by rewrite mdistxx ltW.
have [u hu] := choice (fun i : nat => additive_subgroup_representation_full hG (@hSD _ (hz i).1)).
have hSmall eps : 0 < eps -> exists e : R, 0 < e /\
    forall a b : YT, mdist a b <= e -> modulus a b < eps.
  move=> he.
  have hC : 0 < beta+1 := ltr_wpDl hBeta ltr01.
  have he2 : 0 < eps/2 by rewrite divr_gt0 // ltr0n.
  have [e [he0 hCut]] := holder_positive_power_cutoff hC hDelta he2.
  exists e; split=> // a b hDist.
  rewrite real_norm_metric_distanceE in hDist.
  have hPow := real_power_nonnegative (NY (a-b)) delta.
  have h := hCut _ (real_seminorm_nonnegative hNY.1 (a-b)) hDist.
  have hBeta' : beta <= beta+1 by rewrite lerDl ler01.
  apply: le_lt_trans (ler_wpM2r hPow hBeta') _.
  by apply: le_lt_trans h _; rewrite ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
have hTail eps : 0 < eps -> exists i, forall j, (i<=j)%N -> p j < eps.
  move=> hEps.
  have [i hi] := natural_scaled_reciprocal_tail hs hEps.
  exists i=> j hj; exact: (hi j.+1 (leq_trans hj (leqnSn j))).2.
have hCauchy (eps : R) : 0 < eps -> exists i, forall j l, (i<=j)%N -> (i<=l)%N ->
    @mdist R G (u j) (u l) < eps.
  move=> he.
  have [e [he0 hE]] := hSmall eps he.
  have he2 : 0 < e/2 by rewrite divr_gt0 // ltr0n.
  have [i hi] := hTail _ he2.
  exists i=> j l hj hl.
  have hTri := metric_triangle (z j) y (z l).
  rewrite (metric_sym (z j) y) in hTri.
  have hDist : mdist (z j) (z l) <= e.
    apply: le_trans hTri _; rewrite [e]splitr.
    exact: ltW (ltrD (lt_trans (hz j).2 (hi j hj)) (lt_trans (hz l).2 (hi l hl))).
  have hJU := @hIntegral (z j) (z l) (hz j).1 (hz l).1 (@hPair _ _ (hNear j) (hNear l)).
  rewrite -!(hu _) (@slice_integral_gauge_distance R h2 N k U hU K) lee_fin in hJU.
  exact: le_lt_trans hJU (hE _ _ hDist).
have [v hv] := @integral_flat_current_sequence_complete R h2 N k U hU K u hCauchy.
exists v; split.
- have hOrdinaryLimit : @is_current_flat_sequence_limit R h2 N k U hU K (fun i => S (z i)) (S y).
    move=> eps he.
    have [e [he0 hE]] := hSmall eps he.
    have [i hi] := hTail _ he0.
    exists i=> j hj.
    have hD' := ltW (lt_trans (hz j).2 (hi j hj)).
    apply: le_lt_trans (@hOrdinary y (z j) (@hPair _ _ hyS (hNear j))) _.
    by rewrite lte_fin; exact: hE _ _ hD'.
  have hIntegralLimit : @is_current_flat_sequence_limit R h2 N k U hU K (fun i => S (z i)) (inc v).
    move=> eps he.
    have [i hi] := hv eps he.
    exists i=> j hj; rewrite -(hu j).
    apply: le_lt_trans (@slice_integral_gauge_ordinary_bound R h2 N k U hU K v (u j)) _.
    by rewrite lte_fin; exact: hi j hj.
  exact: (@current_flat_sequence_limit_unique R h2 N k U hU K _ _ _ hIntegralLimit hOrdinaryLimit).
- move=> eps he.
  have [i hi] := hTail eps he.
  have [j hj] := hv eps he.
  pose l := maxn i j.
  exists (z l),(u l); split.
  + exact: (hz l).1.
  + exact: hu l.
  + exact: lt_trans (hz l).2 (hi l (leq_maxl i j)).
  + exact: hj l (leq_maxr i j).
Qed.
End SliceIntegralHolderMetricExtension.
