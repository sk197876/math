(** Menne (2010), proof of Lemma 3.9, p. 384.
    The limiting ratio of normalised counterexamples would still
    be at least M, contradicting the strict gap in Lemma 3.7. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  reals ereal topology sequences normedtype normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  CoveringFamilyUP MetricClosedBalls MetricSubsetBackground EuclideanBallVolume RealMetricBackground
  EllipticCompactSubsequence CompactSupportFunctionUP MeasureUP MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardWeakTopology
  AllardCompactnessStatement.
From Menne2010 Require Import ConeLowerBoundLimits QuasiMonotonicityCompactLimit StationaryLayerRatioContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuasiMonotonicityContradiction.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R m k.+1).
Local Notation GB := (grassmann_bundle R m k.+1).
Local Notation pi := (@grassmann_bundle_point R m k.+1).
Local Notation U := (@metric_open_ball R X (0:X) 1).
Local Notation K r := (@metric_closed_ball R X (0:X) r).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation weight := (@local_varifold_weight R m k.+1 U).
Local Notation variation := (@allard_local_total_first_variation R m k.+1 U).
Local Notation KC := (@compactly_supported_continuous_functions R L).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation ratio := (@menne_3_7_local_ratio R k l).

Theorem menne_3_9_no_normalised_countersequence M l1 l2
    (V_ : nat -> allard_weak_space R L) (T_ : nat -> G) (r_ b c : nat -> R) B :
  @allard_6_4_statement R m k.+1 -> 0 < M -> (forall j : nat, M <> j%:R) ->
  0 < l1 -> l1 < l2 -> l2 < 1 -> 0 <= B ->
  (forall j, is_local_integral_varifold (V_ j)) ->
  (forall j, (weight (V_ j) U <= (M*omega)%:E)%E) ->
  (forall j, b j <= B /\ (variation (V_ j) U <= (b j)%:E)%E) ->
  (forall j f, KC f -> (forall w, 0 <= f w <= 1) ->
    radon_value (V_ j) (fun w => f w * mdist (T_ j) (set_val w).2) <= c j) ->
  (fun j => (b j : R^o)) @ \oo --> 0 -> (fun j => (c j : R^o)) @ \oo --> 0 ->
  (forall j, l1 <= r_ j <= l2) ->
  (forall j, ((M*omega*(r_ j)^+k.+1)%:E < weight (V_ j) (K (r_ j)))%E) -> False.
Proof.
move=> compactness M0 nonintegral l10 ordered l21 B0 integral mass variation_bound tilt_bound
  b_zero c_zero radius_range mass_large.
have [phi [T [V [increasing [member weak]]]]] := @menne_3_9_stationary_limit R k l M V_ T_ b c B
  compactness (ltW M0) B0 integral mass variation_bound tilt_bound b_zero c_zero.
pose I := [set t : real_line_metric R | l1 <= t <= l2].
have compact_I : compact I := @segment_compact R l1 l2.
have radius_in j : I (r_ (phi j)) := radius_range (phi j).
have [psi [r [inc_psi radii]]] := @compact_metric_sequence_subsequence R (real_line_metric R)
  I (fun j => r_ (phi j)) compact_I radius_in.
have r_I : I r.
  apply: (closed_cvg I (compact_closed (@metric_hausdorff R (real_line_metric R)) compact_I) _ r radii).
  by apply: filterE=> j; exact: radius_in.
have range_r : 0 < r < 1.
  have [left right] := andP (r_I : l1 <= r <= l2).
  by apply/andP; split; [exact: lt_le_trans l10 left|exact: le_lt_trans right l21].
pose pick := phi \o psi.
have weak_sub := cvg_comp psi (fun j => V_ (phi j)) (menne_increasing_cvg inc_psi) weak.
have ratio_limit := @menne_3_7_stationary_local_ratio_continuity R k l T M
  (fun j => V_ (pick j)) V (fun j => r_ (pick j)) r (fun j => (integral (pick j)).1)
  member weak_sub range_r radii.
have ratios_large j : M <= ratio (V_ j) (r_ j).
  have weight_measure := allard_local_weight_is_measure (integral j).1.
  have left := (andP (radius_range j)).1.
  have right := le_lt_trans (andP (radius_range j)).2 l21.
  have rj0 := lt_le_trans l10 left.
  have K_U : K (r_ j) `<=` U by move=> x near; exact: le_lt_trans near right.
  have mass_fin : weight (V_ j) (K (r_ j)) \is a fin_num.
    rewrite ge0_fin_numE; last exact: measure_nonnegative weight_measure _.
    exact: le_lt_trans (measure_mono weight_measure K_U) (le_lt_trans (mass j) (ltry _)).
  have positive_den : 0 < omega*(r_ j)^+k.+1.
    exact: mulr_gt0 (euclidean_unit_ball_volumeE R k.+1).2 (exprn_gt0 k.+1 rj0).
  have below := mass_large j.
  rewrite -(fineK mass_fin) lte_fin in below.
  apply: ltW.
  by rewrite /menne_3_7_local_ratio -/weight (ltr_pdivlMr _ _ positive_den) mulrA.
have lower_limit : M <= ratio V r.
  apply: (ler_cvg_to (cvg_cst _) ratio_limit).
  by apply: filterE=> j; exact: ratios_large.
have [N [NM gap]] := @menne_3_7_stationary_layer_uniform_gap R k l T M l1 l2
  compactness M0 nonintegral l10 ordered l21.
have := lt_le_trans NM (le_trans lower_limit (gap V r member r_I)).
by rewrite ltxx.
Qed.

End QuasiMonotonicityContradiction.
