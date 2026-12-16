(** MK2, Lemma 8.2(s), pp. 34–35; proof on p. 37. Let 0 < s ≤ r/2.
    By Lip f ≤ L, f(0) = Q[[0]] and L ≤ δ/2 the graph of f over B(0, s)
    lies in C(T, 0, s, δs/2) (Section8HoleRegions.v). Menne (2012),
    Lemma 5.7(7), applied to V' = V⌞(U_0 × G(n, m)) with a = 0 and
    ρ = s, bounds L^m(C_{0,s}) + ‖V‖(D_{0,s}) by Γ_(7) ‖V‖(B_{0,s}),
    where B_{0,s} = B ∩ C(T, 0, s, δs); the two sets on the left of (s)
    lie in C_{0,s} and D_{0,s}. The second inequality follows from
    Codex's 8.2(r) ([mk2_8_2_r_open_domain]) with 2s in place of s, since
    C(T, 0, s, δs) ⊆ B(0, 2s).

    Lemma 5.7 enters through its exact statement
    [menne2012_5_7_statement]. Representation as in
    Section8LemmaSetting.v and Section8LipschitzBound.v; Γ_(7) is
    [menne2012_gamma7]; L^m is [euclidean_lebesgue_measure]; C_{0,s} and
    D_{0,s} are Codex's [menne_base_defect_set] and
    [menne_cylinder_defect_set]. The bad set B is the extended-real
    [menne_3_15_bad_set] of 5.7; Codex's 8.2(r) uses
    [menne_approximation_bad_set], which compares finite values, and
    [mk2_8_2_bad_set_fine] links the two. The number β(n) of the
    Besicovitch covering theorem is the existential number of
    [mk2_8_2_r_open_domain]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm Hom Bilinear MetricClosedBalls MetricDensities PartialFunctionUP MeasureUP
  MeasureBasic EuclideanBallVolume MetricSubsetBackground EuclideanLebesgueDimensions
  RadonMeasureUP MeasureDensity SummableRealFunctionUP MeasurePushforward
  EuclideanClosedBallCompact RealPower ExtendedPositivePower ContinuousRadonDensity
  CoveringFamilyUP InnerNormInequalities.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements
  ApproximationStatement.
From Menne2012 Require Import BadFibreRegions Lemma57Statement ApproximationBadSet.
From MK2 Require Import HeightCylinderGeometry Section8TiltMeasures Section8LocalBadSetMass
  Section8HoleRegions Section8LemmaSetting Section8LipschitzBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HoleEstimate.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation Em := (R_n R m).
Local Notation Ek := (R_n R k).
Local Notation hP := (@euclidean_inner_productP R (m + k)).
Local Notation X := (inner_metric_space hP).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Xk := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation N := (inner_norm hP).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Nk := (inner_norm (@euclidean_inner_productP R k)).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation QQ Q := (menne_multiple_point_space Xk Q).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation Ball := (@metric_closed_ball R X).

(** Source for [mk2_8_2_s_hypotheses]: MK2, Lemma 8.2(s), p. 34: the
    additional hypotheses 0 ∈ X, f(0) = Q[[0]], L ≤ δ/2 and
    ‖V‖(C(T, 0, s, δs)) ≥ (Q − 1/4) α(m) s^m for 0 < s ≤ r/2.
    Definition. *)
Definition mk2_8_2_s_hypotheses (Q : nat) (L delta r : R) (T : G) (mu : set X -> \bar R)
    (X0 : set Xm) (f : Em -> QQ Q) : Prop :=
  [/\ X0 0, f 0 = menne_repeated_point Q (0 : Xk), L <= delta / 2 &
    forall s, 0 < s <= r / 2 ->
      (((Q%:R - 1 / 4) * omega * s ^+ m)%:E <= mu (menne_cylinder T 0%R s (delta * s)%:E))%E].

Section Core.
Variables (Q : nat) (L M delta epsilon : R).
Hypotheses (Q_pos : (0 < Q)%N) (L_pos : 0 < L) (delta_pos : 0 < delta)
  (menne_epsilon : mk2_8_2_menne_epsilon m k Q L M delta epsilon).

(** Source for [mk2_8_2_s_first_core]: MK2, Lemma 8.2(s), first
    inequality, pp. 34 and 37: for 0 < s ≤ r/2,
    L^m(B(0, s) ∖ X) + ‖V‖(A ∩ C(T, 0, s, δs) ∩ p^{-1}[B(0, s) ∖ X])
      ≤ Γ_(7) ‖V‖(B ∩ C(T, 0, s, δs)),
    by Menne (2012), Lemma 5.7(7), applied to V'. Proof step. *)
Theorem mk2_8_2_s_first_core (gamma r : R) (h : \bar R) (T : G) (p : Hom E Em)
    (q : Hom E Ek) (U : set X) (V : set (Loc U) -> \bar R) (f : Em -> QQ Q) :
  mk2_8_2_data Q M delta r h T p q V -> 0 < gamma <= epsilon ->
  let C := menne_cylinder T 0 r h in
  let mu := local_varifold_weight V in
  let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
    (menne_local_tilt T V) C r gamma in
  let A := C `\` B in
  let X0 := mk2_8_2_X mu p A Q in
  let pm := (fun z : X => (p z : Xm)) in
  mk2_8_2_f_requirement mu p q A f -> mk2_8_2_s_hypotheses L delta r T mu X0 f ->
  forall s, 0 < s <= r / 2 ->
    (Leb (metric_closed_ball (0%R : Xm) s `\` X0) +
      mu (A `&` menne_cylinder T 0%R s (delta * s)%:E `&`
        (pm @^-1` (metric_closed_ball (0%R : Xm) s `\` X0))) <=
      (menne2012_gamma7 R m Q)%:E * mu (B `&` menne_cylinder T 0%R s (delta * s)%:E))%E.
Proof.
move=> data gamma_range C mu B A X0 pm requirement
  [zero_X0 f_zero L_le zero_mass] s /andP [s_pos s_le].
set Cs := menne_cylinder T 0 s (delta * s)%:E.
set base := metric_closed_ball (0 : Xm) s.
have [[_ _ r_pos h_pos h_large] projections [_ sub_U0 _ integral_V _] _ _] := data.
have is_V := integral_V.1.
have measure_mu := mk2_8_2_weight_measure is_V.
have norms := mk2_8_2_projections_norms projections.
have [conclusion bad_eq X1_eq weight_eq _] :=
  mk2_8_2_menne_conclusion Q_pos menne_epsilon data gamma_range requirement.
pose V' := @allard_local_open_restrict R (m + k) m U (mk2_8_2_U0 T r h) V.
pose mu' := local_varifold_weight V'.
have measure_mu' : is_measure mu'.
  apply: mk2_8_2_weight_measure.
  exact: (allard_local_open_restrict_varifold sub_U0 (mk2_8_2_U0_open T r h) is_V).
move: conclusion; rewrite /menne2012_5_7_conclusion /= bad_eq -/B -/A X1_eq -/X0.
move=> [_ [_ [_ [lipschitz [_ local]]]]].
have s_le_r : s <= r.
  apply: le_trans s_le _; rewrite ler_pdivrMr ?ltr0n // ler_peMr ?ler1n //.
  exact: ltW.
have p0 : p 0 = 0 := lin0 (hom_linear p).
have q0 : q 0 = 0 := lin0 (hom_linear q).
have T0 : (set_val T : Hom E E) 0 = 0 := lin0 (hom_linear _).
have small_height : ((delta * s)%:E <= h)%E.
  apply: le_trans (ltW h_large); rewrite lee_fin.
  have first : delta * s <= delta * r := ler_wpM2l (ltW delta_pos) s_le_r.
  apply: le_trans first _; rewrite -mulrA ler_peMl ?ler1n //.
  by rewrite mulr_ge0 // ltW.
have C0 : C 0.
  split; first by rewrite subrr T0 inner_norm0; exact: ltW.
  by rewrite subrr T0 subrr inner_norm0; exact: ltW.
have Cs_C : Cs `<=` C.
  move=> z [hzT hzN]; split; first exact: le_trans hzT s_le_r.
  exact: le_trans hzN small_height.
have Cs_U0 : Cs `<=` mk2_8_2_U0 T r h.
  exact: subset_trans Cs_C (mk2_8_2_cylinder_U0 T r h r_pos).
have radius : s <= r - Nm (p 0) by rewrite p0 inner_norm0 subr0.
have height : ((Nk (q 0) + delta * s)%:E <= h)%E by rewrite q0 inner_norm0 add0r.
have [_ seven] := local 0 s C0 s_pos radius height.
have graph : menne2012_graph_in_cylinder p q X0 f (metric_closed_ball (p 0 : Xm) s)
    (menne_cylinder T 0 s (delta * s / 2)%:E).
  move=> x y hx hbase hy z hpz hqz.
  have base_x : metric_closed_ball (0 : Xm) s x by rewrite -p0.
  have hy_bound := mk2_8_2_s_graph_height zero_X0 f_zero (ltW L_pos) L_le (ltW s_pos)
    lipschitz hx base_x hy.
  split.
  - rewrite subr0 (norms z).1 hpz.
    by move: base_x; rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
  - by rewrite subr0 (norms z).2 hqz lee_fin.
have mass : (((Q%:R - 1 / 4) * omega * s ^+ m)%:E <= mu' Cs)%E.
  by rewrite /mu' (weight_eq _ Cs_U0); apply: zero_mass; rewrite s_pos s_le.
have bound := seven graph mass.
move: bound; rewrite p0 -/Cs.
set Caro := menne_base_defect_set _ _ _ _ _.
set Daro := menne_cylinder_defect_set _ _ _ _ _.
move=> bound.
have [base_sub cylinder_sub] := mk2_8_2_s_defect_regions pm A B Cs base X0.
have baro_eq : mu' (menne_local_bad_set B Cs) = mu (B `&` Cs).
  rewrite /menne_local_bad_set setIC.
  have sub : B `&` Cs `<=` mk2_8_2_U0 T r h by move=> z [_ hz]; exact: Cs_U0.
  by rewrite /mu' (weight_eq _ sub).
rewrite -baro_eq; apply: le_trans _ bound.
apply: leeD.
  exact: (measure_mono (euclidean_lebesgue_is_measure R m) base_sub).
have sub : A `&` Cs `&` (pm @^-1` (base `\` X0)) `<=` mk2_8_2_U0 T r h.
  by move=> z [[_ hz] _]; exact: Cs_U0.
rewrite /mu -(weight_eq _ sub).
exact: (measure_mono measure_mu' cylinder_sub).
Qed.

End Core.

(** Source for [mk2_8_2_local_finite]: Allard 3.1, p. 429: the weight
    and the tilt measure of V ∈ V_m(U) are finite on compact subsets of
    U, by the Radon property of the restriction of V over a compact set.
    Supporting lemma. *)
Lemma mk2_8_2_local_finite (T : G) (U : set X) (V : set (Loc U) -> \bar R) (K : set X) :
  @allard_local_varifold R (m + k) m U V -> compact K -> K `<=` U ->
  (local_varifold_weight V K < +oo /\ menne_local_tilt T V K < +oo)%E.
Proof.
move=> is_V compact_K sub_K.
have is_cut := allard_local_base_cut_varifold is_V compact_K sub_K.
have [_ radon_mu] := allard_3_1 is_cut.
have [[_ radon_tilt] _] := mk2_section8_tilt_radon T is_cut.
have inside : (pi @^-1` K) `<=` pi @^-1` K by [].
split.
- change (allard_local_to_ambient V (pi @^-1` K) < +oo)%E.
  rewrite -(@allard_local_base_cut_agreement R (m + k) m U V K _ inside).
  exact: (@radon_compact_finite R X _ radon_mu _ compact_K).
- change (measure_with_density (allard_local_to_ambient V)
    (real_total_integrand (mk2_hilbert_tilt_weight T)) (pi @^-1` K) < +oo)%E.
  rewrite -(@allard_local_base_cut_density_agreement R (m + k) m U V K _ _ is_V compact_K
    sub_K inside).
  exact: (@radon_compact_finite R X _ radon_tilt _ compact_K).
Qed.

(** Source for [mk2_8_2_bad_set_fine]: Menne (2010), 3.15, and Menne
    (2012), 5.7: where the weight, the total first variation and the
    tilt measure are finite on the closed balls B(z, ρ), z ∈ C,
    0 < ρ < 2r, the bad set B of the extended-real formulation
    ([menne_3_15_bad_set]) is contained in Codex's bad set
    [menne_approximation_bad_set], which compares the finite values.
    Supporting lemma. *)
Lemma mk2_8_2_bad_set_fine (mu variation tilt : set X -> \bar R) (C : set X) (r gamma : R) :
  (forall z rho, C z -> 0 < rho < 2 * r ->
    (mu (Ball z rho) < +oo /\ variation (Ball z rho) < +oo /\ tilt (Ball z rho) < +oo)%E) ->
  (forall A, 0 <= mu A)%E -> (forall A, 0 <= variation A)%E -> (forall A, 0 <= tilt A)%E ->
  menne_3_15_bad_set mu variation tilt C r gamma `<=`
    menne_approximation_bad_set mu variation tilt m C r gamma.
Proof.
move=> finite mu_ge0 variation_ge0 tilt_ge0 z [hz [positive bad]].
split; first exact: hz.
split; first exact: positive.
case: bad=> [[rho [hrho witness]] | [rho [hrho witness]]]; exists rho; split=> //.
- have [mu_fin [variation_fin _]] := finite z rho hz hrho.
  have mu_num : mu (Ball z rho) \is a fin_num by rewrite ge0_fin_numE.
  have variation_num : variation (Ball z rho) \is a fin_num by rewrite ge0_fin_numE.
  left; move: witness.
  by rewrite -(fineK mu_num) -(fineK variation_num) /extended_positive_power -EFinM lte_fin.
- have [mu_fin [_ tilt_fin]] := finite z rho hz hrho.
  have mu_num : mu (Ball z rho) \is a fin_num by rewrite ge0_fin_numE.
  have tilt_num : tilt (Ball z rho) \is a fin_num by rewrite ge0_fin_numE.
  right; move: witness.
  by rewrite -(fineK mu_num) -(fineK tilt_num) -EFinM lte_fin.
Qed.

(** Source for [mk2_8_2_s_second]: MK2, Lemma 8.2(s), second
    inequality, pp. 34 and 37: "Since C(T, 0, s, δs) ⊆ B(0, 2s) and
    2s ≤ r < 2r, the second inequality follows from (r)", that is
    ‖V‖(B ∩ C(T, 0, s, δs)) ≤ 4 m β(n) γ^{−2} Ξ(2s). The number β(n) of
    disjoint families of the Besicovitch covering theorem is the number
    supplied by Codex's 8.2(r) ([mk2_8_2_r_open_domain]); it depends only
    on n. Proof step. *)
Theorem mk2_8_2_s_second :
  exists Nb : nat, (0 < Nb)%N /\
  forall (Q : nat) (M delta gamma r : R) (h : \bar R) (T : G) (p : Hom E Em) (q : Hom E Ek)
      (U : set X) (V : set (Loc U) -> \bar R),
    mk2_8_2_data Q M delta r h T p q V -> 0 < delta <= 1 -> 0 < gamma <= 1 ->
    mk2_8_2_centred gamma r T V ->
    let C := menne_cylinder T 0 r h in
    let mu := local_varifold_weight V in
    let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
      (menne_local_tilt T V) C r gamma in
    forall s, 0 < s <= r / 2 ->
      (mu (B `&` menne_cylinder T 0%R s (delta * s)%:E) <=
        (4 * m%:R * Nb%:R / gamma ^+ 2)%:E * mk2_8_2_Xi T V (2 * s))%E.
Proof.
have [Nb [Nb_pos cover]] := @mk2_8_2_r_open_domain R (m + k) m.
exists Nb; split=> //.
move=> Q M delta gamma r h T p q U V data /andP [delta_pos delta_le1] gamma_range
  [variation_c tilt_c [theta [theta_pos _ ratio]]] C mu B s /andP [s_pos s_le].
have [[m2 _ r_pos _ _] _ [open_U sub_U0 sub_ball integral_V bounded_V] _ _] := data.
have is_V := integral_V.1.
pose Mv := @allard_local_to_ambient R (m + k) m U V.
pose variation := @allard_local_total_first_variation R (m + k) m U V.
pose tilt := menne_local_tilt T V.
have measure_M : is_measure Mv.
  exact: (measure_pushforward_is_measure set_val is_V.1).
have measure_mu : is_measure mu := mk2_8_2_weight_measure is_V.
have measure_variation : is_measure variation.
  exact: allard_local_total_first_variation_is_measure is_V.
have measure_tilt : is_measure tilt.
  apply: (@measure_pushforward_is_measure R GB X pi).
  exact: (@measure_with_density_is_measure R GB Mv measure_M _
    (@continuous_radon_density_nonnegative R GB Mv measure_M (mk2_hilbert_tilt_weight T)
      (fun z => inner_norm_nonnegative _ _))).
have compact_ball (z : X) t : compact (Ball z t).
  exact: (@euclidean_closed_metric_ball_compact R (m + k) z t).
have finite_ball (z : X) t : Ball z t `<=` U ->
    (mu (Ball z t) < +oo /\ variation (Ball z t) < +oo /\ tilt (Ball z t) < +oo)%E.
  move=> sub_t.
  have [mu_fin tilt_fin] := mk2_8_2_local_finite T is_V (compact_ball z t) sub_t.
  by split=> //; split=> //; exact: bounded_V (compact_ball z t) sub_t.
have centred_sub t : t < 4 * r -> Ball 0 t `<=` U.
  by move=> ht z hz; apply: sub_ball; exact: le_lt_trans hz ht.
have fin_num_of (nu : set X -> \bar R) A : is_measure nu -> (nu A < +oo)%E ->
    nu A \is a fin_num.
  by move=> measure_nu finite_A; rewrite ge0_fin_numE // (measure_nonnegative measure_nu).
have mass_fine t : 0 < t < 4 * r ->
    (1 - 1 / 2) * (omega * theta * t ^+ m) <= fine (mu (Ball 0 t)) /\
    fine (mu (Ball 0 t)) <= (1 + 1 / 2) * (omega * theta * t ^+ m).
  move=> t_range.
  have [mu_fin _] := finite_ball 0 t (centred_sub t (andP t_range).2).
  have mu_num := fin_num_of mu _ measure_mu mu_fin.
  have [lower upper] := ratio t t_range.
  rewrite -/mu in lower upper.
  rewrite -(fineK mu_num) !lee_fin [omega * _ * theta]mulrAC in lower upper.
  by split.
have variation_fine t : 0 < t < 4 * r ->
    fine (variation (Ball 0 t)) <
      (gamma / 4 ^+ m.+1) * real_power (fine (mu (Ball 0 t))) (1 - (m%:R : R)^-1).
  move=> t_range.
  have [mu_fin [variation_fin _]] := finite_ball 0 t (centred_sub t (andP t_range).2).
  have mu_num := fin_num_of mu _ measure_mu mu_fin.
  have variation_num := fin_num_of variation _ measure_variation variation_fin.
  have := variation_c t t_range.
  rewrite -/mu -/variation -(fineK mu_num) -(fineK variation_num) /extended_positive_power.
  rewrite -EFinM lte_fin.
  by rewrite [gamma / _]mulrC.
have tilt_fine t : 0 < t < 4 * r ->
    fine (tilt (Ball 0 t)) < (gamma / 4 ^+ m.+1) * fine (mu (Ball 0 t)).
  move=> t_range.
  have [mu_fin [_ tilt_fin]] := finite_ball 0 t (centred_sub t (andP t_range).2).
  have mu_num := fin_num_of mu _ measure_mu mu_fin.
  have tilt_num := fin_num_of tilt _ measure_tilt tilt_fin.
  have := tilt_c t t_range.
  rewrite -/mu -/tilt -(fineK mu_num) -(fineK tilt_num) -EFinM lte_fin.
  by rewrite [gamma / _]mulrC.
have s2_range : 0 < 2 * s < 2 * r.
  rewrite mulr_gt0 //= ltr_pM2l //; apply: le_lt_trans s_le _.
  by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
have normalization_pos : 0 < omega * theta.
  by rewrite mulr_gt0 // (euclidean_unit_ball_volumeE R m).2.
have bound := cover U V T C r (2 * s) gamma (omega * theta) m2 r_pos s2_range gamma_range
  normalization_pos open_U sub_ball is_V bounded_V mass_fine variation_fine tilt_fine.
apply: le_trans bound.
apply: (measure_mono measure_mu)=> z [hB hCs]; split.
- apply: (mk2_8_2_bad_set_fine _ (measure_nonnegative measure_mu)
    (measure_nonnegative measure_variation) (measure_nonnegative measure_tilt) hB).
  move=> w rho hw /andP [_ hrho].
  exact: finite_ball w rho (subset_trans (mk2_8_2_ball_U0 hw hrho) sub_U0).
- apply: (mk2_8_2_s_cylinder_in_ball delta_le1 (ltW s_pos)).
  have [hzT hzN] := hCs; split; first exact: hzT.
  by rewrite (linB (hom_eval_linear _)) hom_of_linearE -lee_fin.
Qed.

(** Source for [mk2_8_2_gamma7_nonnegative]: Menne (2012), 5.7(7),
    p. 28: Γ_(7) = 3 + 2Q + (12Q + 6) 5^m ≥ 0. Supporting lemma. *)
Lemma mk2_8_2_gamma7_nonnegative (Q : nat) : 0 <= menne2012_gamma7 R m Q.
Proof.
have five : 0 <= (5 : R) ^+ m by rewrite exprn_ge0.
have nonnegative_Q : 0 <= (Q%:R : R) by rewrite ler0n.
rewrite /menne2012_gamma7; nra.
Qed.

(** Source for [mk2_8_2_s_of]: MK2, Lemma 8.2(s), pp. 34–35, proof on
    p. 37: under the hypotheses of 8.2 and the additional hypotheses of
    (s), for 0 < s ≤ r/2,
      L^m(B(0, s) ∖ X) + ‖V‖(A ∩ C(T, 0, s, δs) ∩ p^{-1}[B(0, s) ∖ X])
        ≤ Γ_(7) ‖V‖(B ∩ C(T, 0, s, δs)) ≤ 4 m β(n) γ^{−2} Γ_(7) Ξ(2s),
    with Γ_(7) = 3 + 2Q + (12Q + 6) 5^m; from the exact statement of
    Menne (2012), Lemma 5.7. β(n) is the number of disjoint families of
    Codex's 8.2(r); it is chosen before m, Q, L, M, δ. Direct
    formalisation (conditional on 5.7). *)
Theorem mk2_8_2_s_of :
  menne2012_5_7_statement R ->
  exists Nb : nat, (0 < Nb)%N /\
  forall (Q : nat) (L M delta : R), (0 < Q)%N -> 0 < L -> 1 <= M -> 0 < delta < 1 / 2 ->
  exists epsilon : R, 0 < epsilon <= 1 /\
  forall (gamma r : R) (h : \bar R) (T : G) (p : Hom E Em) (q : Hom E Ek) (U : set X)
      (V : set (Loc U) -> \bar R) (f : Em -> QQ Q),
    0 < gamma <= epsilon -> mk2_8_2_data Q M delta r h T p q V ->
    mk2_8_2_centred gamma r T V ->
    let C := menne_cylinder T 0 r h in
    let mu := local_varifold_weight V in
    let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
      (menne_local_tilt T V) C r gamma in
    let A := C `\` B in
    let X0 := mk2_8_2_X mu p A Q in
    let pm := (fun z : X => (p z : Xm)) in
    mk2_8_2_f_requirement mu p q A f -> mk2_8_2_s_hypotheses L delta r T mu X0 f ->
    forall s, 0 < s <= r / 2 ->
      (Leb (metric_closed_ball (0%R : Xm) s `\` X0) +
        mu (A `&` menne_cylinder T 0%R s (delta * s)%:E `&`
          (pm @^-1` (metric_closed_ball (0%R : Xm) s `\` X0))) <=
        (menne2012_gamma7 R m Q)%:E * mu (B `&` menne_cylinder T 0%R s (delta * s)%:E))%E /\
      ((menne2012_gamma7 R m Q)%:E * mu (B `&` menne_cylinder T 0%R s (delta * s)%:E) <=
        (4 * m%:R * Nb%:R / gamma ^+ 2 * menne2012_gamma7 R m Q)%:E *
          mk2_8_2_Xi T V (2 * s))%E.
Proof.
move=> statement.
have [Nb [Nb_pos second]] := mk2_8_2_s_second.
exists Nb; split=> //.
move=> Q L M delta Q_pos L_pos M_ge1 /andP [delta_pos delta_half].
have delta_le1 : delta <= 1.
  by apply: le_trans (ltW delta_half) _; rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
case: (posnP (m + k)%N)=> [n_zero | n_pos].
  exists 1; split; first by rewrite ltr01 lexx.
  move=> gamma r h T p q U V f _ [[m2 _ _ _ _] _ _ _ _].
  exfalso; move: m2; apply/negP; rewrite -ltnNge.
  by apply: leq_ltn_trans (leq_addr k m) _; rewrite n_zero.
have delta_range : 0 < delta <= 1 by rewrite delta_pos delta_le1.
have [epsilon epsilon_le1 menne_epsilon] :=
  mk2_8_2_epsilon_choice statement n_pos Q_pos L_pos M_ge1 delta_range.
exists epsilon; split; first by rewrite menne_epsilon.1 epsilon_le1.
move=> gamma r h T p q U V f gamma_range data centred C mu B A X0 pm requirement
  hypotheses s s_range.
split.
  have first := mk2_8_2_s_first_core Q_pos L_pos delta_pos menne_epsilon data gamma_range
    requirement hypotheses s_range.
  exact: first.
have gamma_one : 0 < gamma <= 1.
  have [gamma_pos gamma_le] := andP gamma_range.
  by rewrite gamma_pos (le_trans gamma_le epsilon_le1).
have bound := second Q M delta gamma r h T p q U V data delta_range gamma_one centred s s_range.
rewrite [4 * _ * _ / _ * _]mulrC [(_ * (4 * _ * _ / _))%:E]EFinM -muleA.
apply: lee_wpmul2l; last exact: bound.
by rewrite lee_fin mk2_8_2_gamma7_nonnegative.
Qed.

End HoleEstimate.
