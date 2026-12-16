(** Menne (2012), Lemma 5.7(7), pp. 28 and 30–32: if a ∈ C(T, 0, r, h),
    0 < ρ ≤ r − |p(a)|, |q(a)| + δ_4 ρ ≤ h,
    graph_Q f|B(p(a), ρ) ⊂ C(T, a, ρ, δ_4 ρ/2) and
    ‖V‖(C(T, a, ρ, δ_4 ρ)) ≥ (Q − 1/4) α(m) ρ^m, then
      L^m(C_{a,ρ}) + ‖V‖(D_{a,ρ}) ≤ Γ_(7) ‖V‖(B_{a,ρ}),
    where Γ_(7) = 3 + 2Q + (12Q + 6) 5^m.

    The proof is Menne's. Write c = 1 − mδ^2. By the coarea estimate
    ([menne2012_5_7_coarea]) with W = B(p(a), ρ) and the partition
    L^m(X_1 ∩ S) + L^m(X_2 ∩ S) = L^m(S) for S ⊂ B(p(a), ρ), which holds
    since X_1 and X_2 are disjoint and L^m measurable and L^m(N) = 0,
    c ‖V‖(C(T, a, ρ, δ_4 ρ)) ≤ ‖V‖(B_{a,ρ}) + Q α(m) ρ^m. If
    α(m) ρ^m ≤ 4 ‖V‖(B_{a,ρ}), the conclusion follows by
    [menne_defect_large_bad_mass]. Otherwise L^m(X_1 ∩ B(p(a), ρ)) > 0 by
    [menne_positive_full_fibre_volume]. For x ∈ X_2 ∩ B(p(a), ρ) with
    Θ^m(L^m ⌞ R^m ∖ X_2, x) = 0, Codex's
    [menne_shifted_defect_ball_selection] yields a ball
    B(ζ, t) = B((1 − θ) x + θ p(a), θ ρ) with x ∈ B(ζ, t) ⊂ B(p(a), ρ) and
    0 < L^m(X_1 ∩ B(ζ, t)) ≤ L^m(X_2 ∩ B(ζ, t))/2. For
    η ∈ X_1 ∩ B(ζ, t), the application of 3.10
    ([menne2012_5_7_shifted_mass]) and the coarea estimate with
    W = B(ζ, t) yield α(m) t^m ≤ 6 ‖V‖(B_{a,ρ} ∩ p^{-1}[B(ζ, t)])
    ([menne_shifted_ball_volume_bound]); hence
    L^m(B(ζ, 5t)) ≤ 6 · 5^m ‖V‖(B_{a,ρ} ∩ p^{-1}[B(ζ, t)]). These x are
    L^m almost all of X_2 ∩ B(p(a), ρ) by Federer 2.9.11
    ([federer_2_9_11]), and Vitali's covering theorem (Federer 2.8.4–2.8.5,
    [menne_fivefold_defect_cover]) gives
    L^m(X_2 ∩ B(p(a), ρ)) ≤ 6 · 5^m ‖V‖(B_{a,ρ}). Since
    L^m(p[B_{a,ρ}]) ≤ ‖V‖(B_{a,ρ}) ([menne2012_5_7_bad_projection]) and
    C_{a,ρ} ∖ N ⊂ (X_2 ∩ B(p(a), ρ)) ∪ p[B_{a,ρ}],
    L^m(C_{a,ρ}) ≤ (1 + 6 · 5^m) ‖V‖(B_{a,ρ}). The coarea estimate with
    W = C_{a,ρ} and [menne_defect_small_bad_mass] conclude.

    Hypotheses. The numbers c, ε and s satisfy the conditions imposed in
    Menne's choice of constants: 1/2 ≤ c and Q − 1/2 ≤ c (Q − 1/4) (these
    follow from 1 − nε^2 ≥ 1/2, (1 − nε^2)(Q − 1/4) ≥ Q − 1/2, m < n and
    δ ≤ ε), ε is a number of 3.10 for (n, Q, M, 1/4, s)
    ([menne_3_11_threshold]), δ ≤ ε, and s^2 (1 + (δ_4/4)^2) ≥ 1, that is
    (s^{-2} − 1)^{1/2} ≤ δ_4/4. The parts 5.7(1) (X_1 and X_2 universally
    measurable, L^m(N) = 0) and 5.7(2) (B is a Borel set) are hypotheses;
    their proofs do not use (7).

    Divergences. Menne normalises r = 1; here r is general, and 3.10 is
    applied with radius 2r (see Lemma57ShiftedMass.v). The coarea estimate
    of [menne2012_5_7_coarea] has X_i ∩ B(p(a), ρ) ∩ W in place of
    X_i ∩ W; the two agree for the sets W ⊂ B(p(a), ρ) used here. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP NormMetricScaleContinuity MeasureUP MeasureBasic
  MeasureSplit MeasureRestriction MeasurePushforward MeasureSetDensity MeasureDensityPoints
  DensityMeasurableSets CenteredBallRelations EuclideanApproximateContext
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  EuclideanMetricSeparability TopologicalBorel BorelRegularMeasureUP MetricSubsetBackground
  PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalWeightRegularity.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements
  ApproximationStatement.
From Menne2012 Require Import UniversalMeasurability BadFibreRegions Lemma57Statement
  ProjectionPairGeometry Lemma57Geometry Lemma57Coarea Lemma57ShiftedMass
  DefectMassArithmetic ShiftedDefectBalls ShiftedDefectVolume ShiftedDefectSelection
  FivefoldDefectCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Part7.
Variables (R : realType) (m k Q : nat) (M s epsilon : R).
Local Notation E := (R_n R (m + k)).
Local Notation P := (@euclidean_inner_productP R (m + k)).
Local Notation X := (inner_metric_space P).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Xk := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Nk := (inner_norm (@euclidean_inner_productP R k)).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation Ball := (@metric_closed_ball R _).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation QQ := (menne_multiple_point_space Xk Q).
Variables (r : R) (h : \bar R) (T : G) (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Local Notation C := (menne_cylinder T 0 r h).
Local Notation U := (menne_ball_union C (2 * r)).
Local Notation Loc := (@metric_subset R GB (pi @^-1` U)).
Variables (V : set Loc -> \bar R) (delta : R) (f : R_n R m -> QQ).
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (m + k) m U V).
Local Notation tilt := (menne_local_tilt T V).
Local Notation B := (menne_3_15_bad_set mu variation tilt C r delta).
Local Notation A := (C `\` B).
Local Notation X1 := (menne2012_X1 mu p A r Q).
Local Notation X2 := (menne2012_X2 mu p A r Q).
Local Notation pm := (fun z : X => (p z : Xm)).
Local Notation c := (1 - m%:R * delta ^+ 2).
Hypotheses (Q_pos : (0 < Q)%N) (projections : menne_3_14_projections T p q)
  (integral_V : is_local_integral_varifold V) (delta_pos : 0 < delta)
  (mass_U : (mu U <= (M * omega * r ^+ m)%:E)%E) (c_half : 1 / 2 <= c)
  (borel_B : borel_set B) (measurable_X1 : menne_universally_measurable R X1)
  (measurable_X2 : menne_universally_measurable R X2)
  (null_N : Leb (menne2012_N mu p A r Q) = 0%E).
Variables (delta4 : R) (a : X) (rho : R).
Hypotheses (delta4_range : 0 <= delta4 <= 1) (C_a : C a) (rho_pos : 0 < rho)
  (rho_r : rho <= r - Nm (p a)) (height : ((Nk (q a) + delta4 * rho)%:E <= h)%E).
Local Notation Ca := (menne_cylinder T a rho (delta4 * rho)%:E).
Local Notation base := (metric_closed_ball (p a : Xm) rho).
Local Notation Baro := (menne_local_bad_set B Ca).
Local Notation Caro := (menne_base_defect_set pm B Ca base X1).
Local Notation Daro := (menne_cylinder_defect_set pm B Ca base X1).
Local Notation nu := (measure_pushforward pm (measure_restrict mu Baro)).

Local Lemma rho_gt0 : 0 < rho.
Proof. exact: rho_pos. Qed.

Local Lemma rho_le_r : rho <= r.
Proof.
by apply: le_trans rho_r _; rewrite gerBl; exact: inner_norm_nonnegative.
Qed.

Local Lemma c_ge : 1 / 2 <= c.
Proof. exact: c_half. Qed.

Local Lemma measure_L : is_measure Leb.
Proof. exact: euclidean_lebesgue_is_measure. Qed.

Local Lemma is_V : allard_local_varifold V.
Proof. exact: integral_V.1. Qed.

Local Lemma measure_mu : is_measure mu.
Proof. exact: allard_local_weight_is_measure is_V. Qed.

Local Lemma closed_L (S : set Xm) : closed S -> measure_measurable Leb S.
Proof.
move=> closed_S.
exact: (borel_regular_borel_measurable measure_L (euclidean_lebesgue_borel_regular R m)
  (closed_borel_set closed_S)).
Qed.

Local Lemma X1_L : measure_measurable Leb X1.
Proof. exact: measurable_X1 _ measure_L closed_L. Qed.

Local Lemma X2_L : measure_measurable Leb X2.
Proof. exact: measurable_X2 _ measure_L closed_L. Qed.

Local Lemma X1_X2 x : X1 x -> ~ X2 x.
Proof. by move=> [_ [sum1 _]] [_ [+ _]]; rewrite sum1 lee_fin; lra. Qed.

Local Lemma base_ball : base `<=` Ball (0 : Xm) r.
Proof.
move=> y hy; rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
have hy' : Nm (y - p a) <= rho by move: hy; rewrite /metric_closed_ball /= inner_metric_distanceE
  euclidean_normB.
have := euclidean_norm_triangle (y - p a) (p a); rewrite subrK=> tri.
apply: le_trans tri _; rewrite -lerBrDr; apply: le_trans hy' _.
exact: rho_r.
Qed.

Local Lemma Leb_base : Leb base = (omega * rho ^+ m)%:E.
Proof. exact: euclidean_closed_ball_normalized_volume (ltW rho_gt0). Qed.

Local Lemma Leb_fin S : S `<=` base -> Leb S \is a fin_num.
Proof.
move=> sub_S; rewrite ge0_fin_numE ?(measure_nonnegative measure_L) //.
by apply: le_lt_trans (measure_mono measure_L sub_S) _; rewrite Leb_base ltey.
Qed.

Local Lemma Ca_U : Ca `<=` U.
Proof.
move=> z Ca_z; exists z.
  exact: (menne2012_5_7_cylinder_sub projections rho_r height).
rewrite /metric_open_ball /= mdistxx.
by have := rho_le_r; have := rho_gt0; lra.
Qed.

Local Lemma mu_fin S : S `<=` Ca -> mu S \is a fin_num.
Proof.
move=> sub_S; rewrite ge0_fin_numE ?(measure_nonnegative measure_mu) //.
apply: le_lt_trans (measure_mono measure_mu (subset_trans sub_S Ca_U)) _.
by apply: le_lt_trans mass_U _; rewrite ltey.
Qed.

Local Lemma Ca_base : Ca `<=` pm @^-1` base.
Proof.
move=> z /(menne_cylinder_projections projections) [hp _].
change (mdist (p a : Xm) (p z : Xm) <= rho).
by have [-> _] := menne_projection_distanceE p q a z.
Qed.

Local Lemma Baro_Ca : Baro `<=` Ca.
Proof. by move=> z []. Qed.

(** Source for [menne2012_5_7_partition]: Menne (2012), proof of 5.7(7),
    p. 31: L^m(X_1 ∩ S) + L^m(X_2 ∩ S) = L^m(S) for S ⊂ B(p(a), ρ), since
    X_1 and X_2 are disjoint L^m measurable sets and
    B(p(a), ρ) ∖ (X_1 ∪ X_2) ⊂ N. Supporting lemma. *)
Lemma menne2012_5_7_partition S : S `<=` base ->
  (Leb (X1 `&` S) + Leb (X2 `&` S) = Leb S)%E.
Proof.
move=> sub_S; rewrite (X1_L S) (X2_L (S `\` X1)).
have -> : Leb (S `\` X1 `\` X2) = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative measure_L) andbT -null_N.
  apply: (measure_mono measure_L)=> x [[Sx nX1] nX2]; split; first exact: base_ball (sub_S x Sx).
  by case.
rewrite adde0 setIC; congr (_ + Leb _)%E; apply/seteqP; split=> x.
  by move=> [X2x Sx]; split=> //; split=> // X1x; exact: X1_X2 X1x X2x.
by move=> [[Sx _] X2x].
Qed.

Local Lemma Leb_partitionR S : S `<=` base ->
  fine (Leb (X1 `&` S)) + fine (Leb (X2 `&` S)) = fine (Leb S).
Proof.
move=> sub_S; rewrite -fineD ?menne2012_5_7_partition //.
  by apply: Leb_fin=> x [_ /sub_S].
by apply: Leb_fin=> x [_ /sub_S].
Qed.

Local Lemma coareaR (W : set Xm) : W `<=` base ->
  c * fine (mu (Ca `&` pm @^-1` W)) <=
    fine (mu (Baro `&` pm @^-1` W)) + Q%:R * fine (Leb (X1 `&` W)) +
      (Q%:R - 1) * fine (Leb (X2 `&` W)).
Proof.
move=> sub_W.
have c_pos : 0 < c by have := c_ge; lra.
have := menne2012_5_7_coarea Q_pos projections integral_V delta_pos delta4_range C_a rho_pos
  rho_r height c_pos borel_B measurable_X1 measurable_X2 null_N W.
have baseW (Y : set Xm) : Y `&` base `&` W = Y `&` W by rewrite -setIA (setIidr sub_W).
rewrite !baseW.
have fin1 : mu (Ca `&` pm @^-1` W) \is a fin_num by apply: mu_fin=> z [].
have fin2 : mu (Baro `&` pm @^-1` W) \is a fin_num by apply: mu_fin=> z [[]].
have fin3 : Leb (X1 `&` W) \is a fin_num by apply: Leb_fin=> x [_ /sub_W].
have fin4 : Leb (X2 `&` W) \is a fin_num by apply: Leb_fin=> x [_ /sub_W].
by rewrite -(fineK fin1) -(fineK fin2) -(fineK fin3) -(fineK fin4) -!EFinM -!EFinD lee_fin.
Qed.

Local Lemma continuous_pm : continuous pm.
Proof.
apply: (@metric_fixed_lipschitz_continuous R X Xm _ 1 ler01)=> x y.
by rewrite mul1r; exact: (menne_projection_distance projections x y).1.
Qed.

Local Lemma measure_nu : is_measure nu.
Proof.
apply: measure_pushforward_is_measure.
exact: measure_restrict_is_measure measure_mu Baro.
Qed.

Local Lemma nu_ball (x : Xm) t : measure_measurable nu (Ball x t).
Proof.
apply: (measure_pushforward_restrictions_iff pm mu (Ball x t)).1.
apply: (allard_local_weight_borel_measurable is_V); apply: closed_borel_set.
apply: preimage_closed; last exact: metric_closed_ball_closed.
by move=> z _; exact: continuous_pm.
Qed.

(** Source for [menne2012_5_7_7]: Menne (2012), Lemma 5.7(7), p. 28, and
    its proof, pp. 30–32: L^m(C_{a,ρ}) + ‖V‖(D_{a,ρ}) ≤ Γ_(7) ‖V‖(B_{a,ρ}),
    under the hypotheses of (7) and the conditions on δ, ε and s of the
    choice of constants. Direct formalisation; 5.7(1)(2) are hypotheses. *)
Theorem menne2012_5_7_7 :
  menne_locally_bounded_variation V -> 1 <= M -> delta <= epsilon ->
  menne_3_11_threshold k m Q M (1 / 4) s epsilon -> 0 <= s ->
  1 <= s ^+ 2 * (1 + (delta4 / 4) ^+ 2) ->
  Q%:R - 1 / 2 <= c * (Q%:R - 1 / 4) ->
  menne2012_f_requirement mu p q A r f ->
  menne2012_graph_in_cylinder p q X1 f base (menne_cylinder T a rho (delta4 * rho / 2)%:E) ->
  (((Q%:R - 1 / 4) * omega * rho ^+ m)%:E <= mu Ca)%E ->
  (Leb Caro + mu Daro <= (menne2012_gamma7 R m Q)%:E * mu Baro)%E.
Proof.
move=> bounded_V M_ge1 delta_eps threshold s_ge0 s_cone c_Q f_req graph mass_Ca.
have c_ge0 : 0 <= c by have := c_ge; lra.
have rho0 := rho_gt0.
have Q_ge1 : 1 <= Q%:R :> R by rewrite ler1n.
have delta4_ge0 : 0 <= delta4 by case/andP: delta4_range.
pose vol := omega * rho ^+ m.
pose bad := fine (mu Baro).
have bad_fin : mu Baro \is a fin_num := mu_fin Baro_Ca.
have bad_ge0 : 0 <= bad by apply: fine_ge0; exact: measure_nonnegative measure_mu _.
have Caro_base : Caro `<=` base by move=> x [].
have Caro_fin := Leb_fin Caro_base.
have Daro_fin : mu Daro \is a fin_num by apply: mu_fin=> z [].
have Ca_fin : mu Ca \is a fin_num by apply: mu_fin.
suff bound : fine (Leb Caro) + fine (mu Daro) <= menne2012_gamma7 R m Q * bad.
  by rewrite -(fineK Caro_fin) -(fineK Daro_fin) -(fineK bad_fin) -EFinD -EFinM lee_fin.
have coarea_base := coareaR (@subset_refl _ base).
rewrite (setIidl Ca_base) (setIidl (subset_trans Baro_Ca Ca_base)) in coarea_base.
have part_base : fine (Leb (X1 `&` base)) + fine (Leb (X2 `&` base)) = vol.
  by rewrite Leb_partitionR // Leb_base.
have full_ge0 : 0 <= fine (Leb (X1 `&` base)).
  by apply: fine_ge0; exact: measure_nonnegative measure_L _.
have short_ge0 : 0 <= fine (Leb (X2 `&` base)).
  by apply: fine_ge0; exact: measure_nonnegative measure_L _.
have mass_lower : (Q%:R - 1 / 4) * vol <= fine (mu Ca).
  by rewrite -lee_fin fineK // mulrA.
have Caro_vol : fine (Leb Caro) <= vol.
  have := fine_le Caro_fin (Leb_fin (@subset_refl _ base))
    (measure_mono measure_L Caro_base).
  by rewrite Leb_base.
case: (leP vol (4 * bad))=> [large | small].
  apply: (@menne_defect_large_bad_mass R m Q vol bad (fine (mu Ca)) _ _ c)=> //.
  - by apply: fine_ge0; exact: measure_nonnegative measure_mu _.
  - by apply: (fine_le Daro_fin Ca_fin); apply: (measure_mono measure_mu)=> z [].
  - have : Q%:R * fine (Leb (X1 `&` base)) + (Q%:R - 1) * fine (Leb (X2 `&` base)) <=
        Q%:R * vol.
      by rewrite -part_base; nra.
    by move: coarea_base; rewrite -/bad; lra.
have vol_pos : 0 < vol by lra.
have omega_pos : 0 < omega by move: vol_pos; rewrite /vol pmulr_lgt0 // exprn_gt0.
have full_pos : 0 < fine (Leb (X1 `&` base)).
  have h1 : (Q%:R - 1 / 2) * vol <= c * (Q%:R - 1 / 4) * vol.
    by apply: ler_wpM2r=> //; exact: ltW.
  have h2 : c * (Q%:R - 1 / 4) * vol <= c * fine (mu Ca).
    by rewrite -mulrA; exact: ler_wpM2l.
  apply: (proj2 (@menne_positive_full_fibre_volume R Q vol _ _ bad vol_pos full_ge0 short_ge0
    part_base _ _)); first by lra.
  by move: coarea_base; rewrite -/bad; lra.
(* The shifted balls. *)
pose Vrel := @centered_closed_ball_relation R [the metricType R of Xm].
have [_ [Z_L [_ [_ Z_iff]]]] := federer_2_9_11 X2 (euclidean_approximate_context R m).
have null_Z := Z_iff.1 X2_L.
set Z := measure_density_complement_zero_points _ _ X2 in Z_L null_Z.
pose D := X2 `&` base `&` Z.
pose F := [set S : set Xm | exists (y : Xm) (t : R), 0 < t <= rho /\ S = Ball y t /\
  S `<=` base /\ (Leb S <= 6%:E * nu S)%E].
have cover : D `<=` \bigcup_(S in F) S.
  move=> x [[X2x base_x] Zx].
  have partition (t : R) : 0 <= t <= 1 ->
      menne_shifted_defect_volume x (p a) rho X1 t +
        menne_shifted_defect_volume x (p a) rho X2 t = omega * (t * rho) ^+ m.
    move=> /andP [t_ge0 t_le1]; rewrite /menne_shifted_defect_volume (max_r t_ge0).
    have sub := menne_shifted_ball_within_base base_x t_le1.
    rewrite Leb_partitionR // /menne_shifted_defect_ball.
    by rewrite euclidean_closed_ball_normalized_volume ?mulr_ge0 // ltW.
  have full1 : 0 < menne_shifted_defect_volume x (p a) rho X1 1.
    rewrite /menne_shifted_defect_volume (max_r ler01) /menne_shifted_defect_ball.
    by rewrite scale1r addrC subrK mul1r.
  have [t [/andP [t_pos t_le1] [Bt_x [Bt_base /andP [Ft_pos Ft_half]]]]] :=
    menne_shifted_defect_ball_selection (full := X1) (short := X2) rho_pos base_x
      (fun y X1y X2y => X1_X2 X1y X2y) Zx partition full1.
  rewrite /menne_shifted_defect_volume (max_r (ltW t_pos)) in Ft_pos Ft_half.
  pose zeta := x + t *: (p a - x).
  pose t' := t * rho.
  have t'_pos : 0 < t' by exact: mulr_gt0.
  have t'_rho : t' <= rho by rewrite /t'; nra.
  have ball_base : Ball zeta t' `<=` base := Bt_base.
  have [eta [X1_eta eta_ball]] : exists eta, X1 eta /\ Ball zeta t' eta.
    apply: contrapT=> none; move: Ft_pos.
    have -> : X1 `&` menne_shifted_defect_ball x (p a) rho t = set0.
      by apply/seteqP; split=> y // [X1y By]; apply: none; exists y.
    by rewrite (measure_empty measure_L) ltxx.
  have shifted := menne2012_5_7_shifted_mass (zeta := zeta) (eta := eta) (t := t') projections
    integral_V bounded_V mass_U M_ge1 delta_pos delta_eps threshold s_ge0 s_cone delta4_ge0
    f_req graph rho_le_r t'_pos t'_rho ball_base X1_eta eta_ball.
  have coarea_t := coareaR ball_base.
  have part_t := Leb_partitionR ball_base.
  rewrite euclidean_closed_ball_normalized_volume /= in part_t; last exact: ltW.
  have nu_fin : nu (Ball zeta t') \is a fin_num by apply: mu_fin=> z [[]].
  have shiftedR : (Q%:R - 1 / 4) * omega * t' ^+ m <= fine (mu (Ca `&` pm @^-1` Ball zeta t')).
    by rewrite -lee_fin fineK //; apply: mu_fin=> z [].
  have vol_t : omega * t' ^+ m <= 6 * fine (nu (Ball zeta t')).
    apply: (menne_shifted_ball_volume_bound (Q := Q) part_t Ft_half).
    have h1 : (Q%:R - 1 / 2) * (omega * t' ^+ m) <= c * (Q%:R - 1 / 4) * (omega * t' ^+ m).
      apply: ler_wpM2r=> //; apply: mulr_ge0; first exact: ltW.
      exact: exprn_ge0 (ltW t'_pos).
    have h2 : c * (Q%:R - 1 / 4) * (omega * t' ^+ m) <=
        c * fine (mu (Ca `&` pm @^-1` Ball zeta t')).
      by rewrite -mulrA; apply: ler_wpM2l=> //; rewrite mulrA.
    by move: coarea_t; lra.
  exists (Ball zeta t'); last exact: Bt_x.
  exists zeta, t'; split; first by rewrite t'_pos.
  split=> //; split=> //.
  rewrite euclidean_closed_ball_normalized_volume; last exact: ltW.
  by rewrite -(fineK nu_fin) -EFinM lee_fin.
have balls S : F S -> exists (y : Xm) (t : R), 0 < t <= rho /\ S = Ball y t.
  by move=> [y [t [range [-> _]]]]; exists y, t.
have cost (y : Xm) (t : R) : F (Ball y t) ->
    Ball y t `<=` base /\ measure_measurable nu (Ball y t) /\
    (Leb (Ball y (5 * t)) <= (6 * 5 ^+ m)%:E * nu (Ball y t))%E.
  move=> [z [t0 [/andP [t0_pos _] [eq_ball [sub_base cost_S]]]]].
  split=> //; split; first exact: nu_ball.
  have t_ge0 : 0 <= t.
    have : Ball y t z by rewrite eq_ball /metric_closed_ball /= mdistxx ltW.
    by apply: le_trans; exact: mdist_ge0.
  have -> : Leb (Ball y (5 * t)) = ((5 ^+ m)%:E * Leb (Ball y t))%E.
    rewrite !euclidean_closed_ball_normalized_volume ?mulr_ge0 //.
    by rewrite exprMn mulrCA EFinM.
  have -> : ((6 * 5 ^+ m)%:E = (5 ^+ m)%:E * 6%:E :> \bar R)%E by rewrite -EFinM mulrC.
  by rewrite -muleA; apply: lee_wpmul2l=> //; rewrite lee_fin exprn_ge0.
have D_bound := menne_fivefold_defect_cover measure_L measure_nu
  (mulr_ge0 (ler0n _ 6) (exprn_ge0 _ (ler0n _ 5))) (euclidean_metric_separable R m)
  balls cover cost.
have nu_base : nu base = mu Baro.
  by rewrite /measure_pushforward /measure_restrict (setIidl (subset_trans Baro_Ca Ca_base)).
rewrite nu_base in D_bound.
have X2_D : (Leb (X2 `&` base) <= Leb D)%E.
  rewrite (Z_L (X2 `&` base)).
  have -> : Leb (X2 `&` base `\` Z) = 0%E.
    apply/eqP; rewrite eq_le (measure_nonnegative measure_L) andbT -null_Z.
    by apply: (measure_mono measure_L)=> y [[]].
  by rewrite adde0.
have Caro_cover : Caro `<=` (X2 `&` base `|` pm @` Baro) `|` menne2012_N mu p A r Q.
  move=> y [base_y not_good].
  case: (pselect ((pm @` Baro) y))=> [img | no_img]; first by left; right.
  case: (pselect (X2 y))=> [X2y | nX2y]; first by left; left.
  right; split; first exact: base_ball.
  by case=> // X1y; apply: not_good.
have Caro_bound : (Leb Caro <= (6 * 5 ^+ m)%:E * mu Baro + mu Baro)%E.
  apply: le_trans (measure_binary_cover measure_L Caro_cover) _.
  rewrite null_N adde0; apply: le_trans (measure_binary_cover measure_L (@subset_refl _ _)) _.
  apply: leeD; first exact: le_trans X2_D D_bound.
  by apply: (menne2012_5_7_bad_projection (q := q) delta).
have Caro_boundR : fine (Leb Caro) <= (1 + 6 * 5 ^+ m) * bad.
  move: Caro_bound; rewrite -(fineK Caro_fin) -(fineK bad_fin) -EFinM -EFinD lee_fin.
  by rewrite -/bad; nra.
have coarea_C := coareaR Caro_base.
have part_C := Leb_partitionR Caro_base.
have bad_C : fine (mu (Baro `&` pm @^-1` Caro)) <= bad.
  apply: (fine_le _ bad_fin); first by apply: mu_fin=> z [[]].
  by apply: (measure_mono measure_mu)=> z [].
have short_C : 0 <= fine (Leb (X2 `&` Caro)).
  by apply: fine_ge0; exact: measure_nonnegative measure_L _.
apply: (@menne_defect_small_bad_mass R m Q bad _ _ c)=> //.
- by apply: fine_ge0; exact: measure_nonnegative measure_mu _.
- have : Q%:R * fine (Leb (X1 `&` Caro)) + (Q%:R - 1) * fine (Leb (X2 `&` Caro)) <=
      Q%:R * fine (Leb Caro).
    by rewrite -part_C; nra.
  by move: coarea_C; lra.
Qed.

End Part7.
