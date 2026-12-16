(** Menne (2010), proof of Lemma 3.7, p. 383. Weak convergence
    in the unit ball gives the open and compact ball bounds.
    The limiting parallel layers give zero mass on the sphere,
    so the normalised mass converges even as the radius varies. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals constructive_ereal ereal topology sequences normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls CoveringFamilyUP MetricSubsetBackground MetricSubsetSeparability EuclideanBallVolume EuclideanClosedBallCompact
  MeasureUP MeasureBasic MeasurePushforward MeasureAlmostUP BorelRegularMeasureUP TopologicalBorel
  RealMetricBackground EllipticCompactSubsequence.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalWeightRegularity AllardLocalLimitStationary AllardLocalVarifoldSimilarity
  AllardLocalFiniteAmbientIntegral AllardRadonMeasures AllardWeakTopology AllardWeakConvergence
  AllardFirstVariationFunctional AllardCompactnessStatement AllardImageVarifoldMaps
  AllardRectifiableSeries.
From Menne2010 Require Import MovingBallDensityRatio StationaryLayerSphere StationaryLayerLocalCompactness
  StationaryLayerBallComparison StationaryRatioAttainment ConeLowerBoundLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryLayerRatioContinuity.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation GB := (grassmann_bundle R m k.+1).
Local Notation pi := (@grassmann_bundle_point R m k.+1).
Local Notation B := (@metric_open_ball R X (0:X)).
Local Notation C := (@metric_closed_ball R X (0:X)).
Local Notation U := (B 1).
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation ambient := (@allard_local_to_ambient R m k.+1 U).
Local Notation mu W := (varifold_weight (ambient W)).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Variable T : projection_grassmann R m k.+1.

Definition menne_3_7_local_ratio (V : allard_weak_space R L) (r : R) : R :=
  fine (mu V (C r))/(omega*r^+k.+1).

Theorem menne_3_7_stationary_local_family_ambient M (V : allard_weak_space R L) :
  @menne_3_7_stationary_local_family R k l T M V ->
  is_integral_varifold (ambient V) /\ is_stationary_in (ambient V) U /\
  measure_almost_everywhere_on (ambient V) (pi @^-1` U) [set z : GB | z.2 = T] /\
  (mu V U <= (M*omega)%:E)%E.
Proof.
move=> [integral [stationary [plane bounded]]].
have open_U := @metric_open_ball_open R X 0 1.
have finite_V : (V setT < +oo)%E := le_lt_trans bounded (ltry _).
split.
- exact: (@allard_finite_local_to_ambient_integral R m k.+1 U V open_U integral finite_V).
split.
- exact: (@allard_finite_local_to_ambient_stationary R m k.+1 U V open_U integral.1 finite_V stationary).
split.
- rewrite /measure_almost_everywhere_on /allard_local_to_ambient /measure_pushforward.
  have equal : inc @^-1` ((pi @^-1` U) `\` [set z : GB | z.2 = T]) = [set z : L | (inc z).2 <> T].
    by apply/seteqP; split=> z; [case | move=> zT; split=> //; exact: set_valP z].
  by rewrite equal.
- rewrite varifold_weightE /allard_local_to_ambient /measure_pushforward.
  have all_in : inc @^-1` (pi @^-1` U) = setT.
    by apply/seteqP; split=> // z _; exact: set_valP z.
  by rewrite all_in.
Qed.

Theorem menne_3_7_stationary_local_ratio_continuity M
    (V_ : nat -> allard_weak_space R L) (V : allard_weak_space R L) (r_ : nat -> R) (r : R) :
  (forall j, allard_local_varifold (V_ j)) ->
  @menne_3_7_stationary_local_family R k l T M V ->
  V_ @ \oo --> V -> 0 < r < 1 -> (fun j => (r_ j : R^o)) @ \oo --> r ->
  (fun j => (menne_3_7_local_ratio (V_ j) (r_ j) : R^o)) @ \oo --> menne_3_7_local_ratio V r.
Proof.
move=> is_V_ member weak range_r converges_r.
have is_V := member.1.1.
have open_U := @metric_open_ball_open R X 0 1.
have finite_V : (V setT < +oo)%E := le_lt_trans member.2.2.2 (ltry _).
have [integral_ambient [stationary_ambient [plane_ambient _]]] := menne_3_7_stationary_local_family_ambient member.
have sphere := @menne_3_7_stationary_sphere_null R k.+1 l (ambient V) T r
  (ltn0Sn k) range_r integral_ambient stationary_ambient plane_ambient.
have radon (W : set L -> \bar R) : allard_local_varifold W -> is_allard_radon_measure W.
  by move=> [measure regular]; exact: allard_2_6_2_federer_to_allard measure regular.
have [D [countable_D dense_D]] := @metric_subset_separable R GB (pi @^-1` U)
  (@grassmann_bundle_separable R m k.+1).
have [open_lower compact_upper] := (@allard_2_6_2_c R L D countable_D dense_D
  (@allard_local_bundle_locally_compact R m k.+1 U open_U) V_ V
  (fun j => radon _ (is_V_ j)) (radon _ is_V)).1 weak.
have measure_V := allard_local_weight_is_measure is_V.
have regular_V := allard_local_weight_borel_regular open_U is_V.
have total : mu V setT = V setT.
  by rewrite varifold_weightE /allard_local_to_ambient /measure_pushforward !preimage_setT.
apply: (@menne_3_7_moving_ball_density_ratio R X 0 k.+1 (fun j => mu (V_ j)) (mu V) r_ r
  measure_V (fun j => allard_local_weight_is_measure (is_V_ j)) range_r converges_r _ sphere).
- move=> t _; split.
  + exact: (borel_regular_open_measurable regular_V (@metric_open_ball_open R X 0 t)).
  + split.
    * exact: (borel_regular_borel_measurable measure_V regular_V
        (closed_borel_set (@metric_closed_ball_closed R X 0 t))).
    * rewrite -total in finite_V.
      exact: le_lt_trans (measure_mono measure_V (subsetT (C t))) finite_V.
- move=> t _.
  have open_pre : open (inc @^-1` (pi @^-1` B t)).
    apply: ((continuousP inc).1 (@metric_subset_inclusion_continuous R GB (pi @^-1` U))).
    exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R m k.+1)
      (B t) (@metric_open_ball_open R X 0 t)).
  exact: open_lower _ open_pre.
- move=> t /andP [_ t1].
  have inside : C t `<=` U by move=> x close; exact: le_lt_trans close t1.
  exact: compact_upper _ (@allard_local_compact_preimage R m k.+1 U (C t)
    (@euclidean_closed_metric_ball_compact R m 0 t) inside).
Qed.

Theorem menne_3_7_stationary_local_ratio_strict M (V : allard_weak_space R L) r :
  @menne_3_7_stationary_local_family R k l T M V ->
  (forall j : nat, M <> j%:R) -> 0 < r < 1 -> menne_3_7_local_ratio V r < M.
Proof.
move=> member nonintegral range.
have [r0 _] := andP range.
have [integral [stationary [plane mass]]] := menne_3_7_stationary_local_family_ambient member.
have estimate := @menne_3_7_stationary_ball_ratio_strict R k.+1 l (ambient V) T M r
  (ltn0Sn k) range nonintegral integral stationary plane mass.
have hm := allard_local_weight_is_measure member.1.1.
have numerator_finite : mu V (C r) \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative hm _.
  exact: lt_trans estimate (ltry _).
have bound : fine (mu V (C r)) < M*omega*r^+k.+1.
  by move: estimate; rewrite -(fineK numerator_finite) lte_fin.
have denominator0 : 0 < omega*r^+k.+1.
  exact: mulr_gt0 (euclidean_unit_ball_volumeE R k.+1).2 (exprn_gt0 k.+1 r0).
by rewrite /menne_3_7_local_ratio (ltr_pdivrMr _ _ denominator0) mulrA.
Qed.

Local Notation F M := (@menne_3_7_stationary_local_family R k l T M).
Local Notation S := [the choiceType of (allard_weak_space R L * real_line_metric R)%type].
Local Notation admissible M l1 l2 := [set x : S | F M x.1 /\ l1 <= x.2 <= l2].
Local Notation ratio := (fun x : S => menne_3_7_local_ratio x.1 x.2).

Theorem menne_3_7_stationary_layer_maximum M l1 l2 :
  @allard_6_4_statement R m k.+1 ->
  0 < M -> (forall j : nat, M <> j%:R) -> 0 < l1 -> l1 < l2 -> l2 < 1 ->
  exists V : allard_weak_space R L, exists r : R,
    F M V /\ l1 <= r <= l2 /\
    menne_3_7_local_ratio V r = sup (ratio @` admissible M l1 l2) /\
    menne_3_7_local_ratio V r < M.
Proof.
move=> compactness M0 nonintegral l10 ordered l21.
have open_U := @metric_open_ball_open R X 0 1.
have interval t : l1 <= t <= l2 -> 0 < t < 1.
  by move=> /andP [t_lo t_hi]; apply/andP; split; [exact: lt_le_trans l10 t_lo|exact: le_lt_trans t_hi l21].
have nonempty : admissible M l1 l2 !=set0.
  have [integral stationary] := @allard_zero_local_integral_varifold R m k.+1 U open_U.
  exists ((fun _ : set L => 0%E), l1); split; last by rewrite lexx (ltW ordered).
  split; first exact: integral.
  split; first exact: stationary.
  split=> //=; rewrite lee_fin.
  exact: mulr_ge0 (ltW M0) (ltW (euclidean_unit_ball_volumeE R k.+1).2).
have strict x : admissible M l1 l2 x -> ratio x < M.
  case: x=> V r [member bounds].
  exact: menne_3_7_stationary_local_ratio_strict member nonintegral (interval r bounds).
have compact_continuous (x_ : nat -> S) (members : forall j, admissible M l1 l2 (x_ j)) :
    exists (phi : nat -> nat) (x : S), admissible M l1 l2 x /\
      (forall j, (phi j < phi j.+1)%N) /\ (fun j => (ratio (x_ (phi j)) : R^o)) @ \oo --> ratio x.
  have [phi [V [increasing [member [weak _]]]]] := @menne_3_7_stationary_local_subsequence R k l T M
    (fun j => (x_ j).1) compactness (ltW M0) (fun j => (members j).1).
  pose I := [set t : real_line_metric R | l1 <= t <= l2].
  have compact_I : compact I := @segment_compact R l1 l2.
  have radius_in j : I (x_ (phi j)).2 := (members (phi j)).2.
  have [psi [r [inc_psi radii]]] := @compact_metric_sequence_subsequence R (real_line_metric R)
    I (fun j => (x_ (phi j)).2) compact_I radius_in.
  have closed_I := compact_closed (@metric_hausdorff R (real_line_metric R)) compact_I.
  have r_I : I r.
    apply: (closed_cvg I closed_I _ r radii).
    by apply: filterE=> j; exact: radius_in.
  have r_range : l1 <= r <= l2 := r_I.
  have mono_phi a b : (a < b)%N -> (phi a < phi b)%N.
    exact (@homo_ltn nat phi (fun x y => (x < y)%N)
      (fun _ _ _ ab bc => ltn_trans ab bc) increasing a b).
  exists (phi \o psi), (V,r); split; first by split.
  split; first by move=> j; exact: mono_phi (inc_psi j).
  have weak_sub := cvg_comp psi (fun j => (x_ (phi j)).1) (menne_increasing_cvg inc_psi) weak.
  exact: (@menne_3_7_stationary_local_ratio_continuity M
    (fun j => (x_ (phi (psi j))).1) V (fun j => (x_ (phi (psi j))).2) r
    (fun j => (members (phi (psi j))).1.1.1) member weak_sub (interval r r_range) radii).
have [[V r] [member attained]] := @menne_3_7_stationary_ratio_attainment R S (admissible M l1 l2) ratio M
  nonempty (fun x hx => ltW (strict x hx)) compact_continuous.
exists V, r; split; first exact: member.1.
split; first exact: member.2.
by split; [exact: attained | exact: strict _ member].
Qed.

Corollary menne_3_7_stationary_layer_uniform_gap M l1 l2 :
  @allard_6_4_statement R m k.+1 ->
  0 < M -> (forall j : nat, M <> j%:R) -> 0 < l1 -> l1 < l2 -> l2 < 1 ->
  exists N : R, N < M /\ forall V r, F M V -> l1 <= r <= l2 -> menne_3_7_local_ratio V r <= N.
Proof.
move=> compactness M0 nonintegral l10 ordered l21.
have [V [r [member [bounds [attained strict]]]]] := @menne_3_7_stationary_layer_maximum M l1 l2
  compactness M0 nonintegral l10 ordered l21.
pose E := ratio @` admissible M l1 l2.
have has_E : has_sup E.
  split; first by exists (ratio (V,r)), (V,r).
  exists M=> _ [[W t] [in_family /andP[lower upper]] <-].
  have range : 0 < t < 1.
    by apply/andP; split; [exact: lt_le_trans l10 lower|exact: le_lt_trans upper l21].
  exact: ltW (menne_3_7_stationary_local_ratio_strict in_family nonintegral range).
exists (menne_3_7_local_ratio V r); split=> // W t in_family range.
rewrite attained; apply: (sup_upper_bound has_E).
by exists (W,t).
Qed.

End StationaryLayerRatioContinuity.
