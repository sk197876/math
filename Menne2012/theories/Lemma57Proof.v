(** Menne (2012), Lemma 5.7(1)–(7), pp. 27–32: the proof of the statement
    [menne2012_5_7_statement] from Menne (2010), 3.11 (Menne (2012), 3.10),
    Menne (2009), 2.5 (Menne (2012), 3.4), Menne (2012), 3.14, and the
    existence of the constants γ of Menne (2010), 3.3.

    Choice of constants (Menne, p. 30). For m ∈ P with m < n and k = n − m
    let γ be given by [menne2012_isoperimetric_constants]; let
    η = inf{δ_2/2, (2γm)^{-m}/α(m)}, and let s ∈ (0, 1) with
    s^2 (1 + (δ_4/4)^2) = 1, that is (s^{-2} − 1)^{1/2} = δ_4/4. The number
    ε is not larger than ε_{3.14}(m, n, Q, L, M, δ_1, …, δ_4, δ_5') with
    δ_5' = inf{δ_5, (2γm)^{-m}/α(m)}, (2γ)^{-1}, ε_{3.10}(n, Q + 1, M, η, s),
    ε_{3.10}(n, Q, M, 1/4, s), (4Qn)^{-1} and 1, for every such m; the last
    two give 1 − mδ^2 ≥ 1/2 and (1 − mδ^2)(Q − 1/4) ≥ Q − 1/2 for
    0 < δ ≤ ε. A finite minimum over m < n replaces Menne's infimum
    ([menne2012_uniform_epsilon]).

    Proof of (1). X_1 and X_2 are the full and short fibre sets of Codex's
    [menne_good_fibre_density_measurable] (by 3.14(2), 5.2(2) and 5.5),
    since the density sum over a fibre whose points have densities in
    P ∪ {0} is the sum of the natural density values; L^m(N) = 0 is
    3.14(1). Parts (2), (4) and (5) are 3.14(2), (3) and (4). Part (3) is
    [menne2012_5_7_3], part (6) is Codex's [menne_5_7_6] and part (7) is
    [menne2012_5_7_7].

    Divergences. Menne's s also satisfies (s^{-2} − 1)^{1/2} ≤ L; this
    enters only in (8) and (9), which are not stated, and so do the
    requirements on ε that serve only (8) and (9). Menne requires
    1 − nε^2 ≥ 1/2 and (1 − nε^2)(Q − 1/4) ≥ Q − 1/2; here ε ≤ (4Qn)^{-1}
    and ε ≤ 1 give the two inequalities with m δ^2 in place of n ε^2,
    which is what the proof of (7) uses. The divergences of the statement
    are those of Lemma57Statement.v; the correction of the proof of (3) is
    recorded in Lemma57Part3.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP MetricDensities PartialFunctionUP MeasureUP
  MappingMultiplicity NonnegativeSum NonnegativeSumSupport EuclideanBallVolume TopologicalBorel
  EuclideanLebesgueDimensions EuclideanMetricSeparability EuclideanMetricCompleteness
  NormMetricScaleContinuity MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement AllardLocalWeightRegularity.
From Menne2010 Require Import MatchingMetric MultilayerStatements DensityLowerBoundStatement
  ApproximationStatement Menne2009Statements.
From Menne2012 Require Import UniversalMeasurability BadFibreRegions GoodFibreMeasurability
  NaturalFibreMultiplicity FibreDensityMeasurability Lemma57Statement Lemma314Statement
  Lemma57Approximation ProjectionPairGeometry Lemma57Geometry Lemma57ShiftedMass
  Lemma57Part3 Lemma57Part7.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Parts16.
Variables (R : realType) (m k Q : nat).
Local Notation E := (R_n R (m + k)).
Local Notation P := (@euclidean_inner_productP R (m + k)).
Local Notation X := (inner_metric_space P).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Ball := (@metric_closed_ball R _).
Variables (r : R) (h : \bar R) (T : G) (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Local Notation C := (menne_cylinder T 0 r h).
Local Notation U := (menne_ball_union C (2 * r)).
Local Notation Loc := (@metric_subset R GB (pi @^-1` U)).
Variables (V : set Loc -> \bar R) (delta : R).
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (m + k) m U V).
Local Notation tilt := (menne_local_tilt T V).
Local Notation B := (menne_3_15_bad_set mu variation tilt C r delta).
Local Notation A := (C `\` B).
Local Notation X1 := (menne2012_X1 mu p A r Q).
Local Notation X2 := (menne2012_X2 mu p A r Q).
Local Notation pm := (fun z : X => (p z : Xm)).
Local Notation locus := (@menne_natural_density_locus R X mu m).
Local Notation value := (@menne_natural_density_value R X mu m).
Hypothesis projections : menne_3_14_projections T p q.

Local Lemma continuous_pm : continuous pm.
Proof.
apply: (@metric_fixed_lipschitz_continuous R X Xm _ 1 ler01)=> x y.
by rewrite mul1r; exact: (menne_projection_distance projections x y).1.
Qed.

(** Source for [menne2012_fibre_sum_natural]: Menne (2012), proof of
    5.7(1), p. 30: if Θ^m(‖V‖, z) ∈ P ∪ {0} for z ∈ A(x), then
    Σ_{z ∈ A(x)} Θ^m(‖V‖, z) is the sum of the natural density values.
    Supporting lemma. *)
Lemma menne2012_fibre_sum_natural (x : Xm) :
  (forall z, menne2012_fibre p A x z -> menne2012_natural_density mu z) ->
  nonnegative_sum (menne2012_fibre p A x) (upper_metric_density m mu) =
    @menne_natural_fibre_sum R X Xm pm A value x.
Proof.
move=> natural; apply: nonnegative_sum_ext=> z fz.
have [j graph_j] := natural z fz.
by rewrite (menne_natural_density_valueE graph_j) graph_j.1.
Qed.

Local Lemma natural_locus z : menne2012_natural_density mu z <-> locus z.
Proof. by split=> [[j graph_j] | [j _ graph_j]]; exists j. Qed.

Local Lemma X1E : X1 = @menne_full_fibre_set R X Xm pm A locus value (Ball (0 : Xm) r) Q.
Proof.
apply/seteqP; split=> x [ball_x].
  move=> [sum natural]; split=> //; split; first by move=> z /natural /natural_locus.
  by rewrite -menne2012_fibre_sum_natural.
move=> [all_natural sum].
have natural z : menne2012_fibre p A x z -> menne2012_natural_density mu z.
  by move=> fz; apply/natural_locus; exact: all_natural.
by split=> //; split=> //; rewrite menne2012_fibre_sum_natural.
Qed.

Local Lemma X2E : (0 < Q)%N ->
  X2 = @menne_short_fibre_set R X Xm pm A locus value (Ball (0 : Xm) r) Q.
Proof.
move=> Q_pos; have QE : (Q.-1%:R : R) = Q%:R - 1 by rewrite -subn1 natrB.
apply/seteqP; split=> x [ball_x].
  move=> [sum natural]; split=> //; split; first by move=> z /natural /natural_locus.
  by rewrite -menne2012_fibre_sum_natural // QE.
move=> [all_natural sum].
have natural z : menne2012_fibre p A x z -> menne2012_natural_density mu z.
  by move=> fz; apply/natural_locus; exact: all_natural.
by split=> //; split=> //; rewrite menne2012_fibre_sum_natural // -QE.
Qed.

(** Source for [menne2012_5_7_1_measurable]: Menne (2012), proof of
    5.7(1), p. 30: “By 3.14(2), 5.2(2) and 5.5 the sets X_1 and X_2 are
    universally measurable.” Proof step, from Codex's
    [menne_good_fibre_density_measurable]. *)
Theorem menne2012_5_7_1_measurable :
  (0 < Q)%N -> is_local_integral_varifold V -> (mu U < +oo)%E -> borel_set A ->
  menne_universally_measurable R X1 /\ menne_universally_measurable R X2.
Proof.
move=> Q_pos integral_V finite_U borel_A.
have derivation := allard_local_weight_derivation_measure
  (@menne_ball_union_open R m k C (2 * r)) integral_V.1 finite_U.
have := @menne_good_fibre_density_measurable R X mu m Xm pm A (Ball (0 : Xm) r) Q derivation
  (@euclidean_metric_complete R (m + k)) (@euclidean_metric_separable R (m + k))
  (@metric_hausdorff R Xm) continuous_pm borel_A
  (closed_borel_set (@metric_closed_ball_closed R _ _ _)).
by rewrite -X1E -X2E.
Qed.

(** Source for [menne2012_5_7_6]: Menne (2012), Lemma 5.7(6), p. 28, and
    its proof, p. 30: B_{a,ρ} is a Borel set and C_{a,ρ}, D_{a,ρ} are
    universally measurable. Direct formalisation from Codex's
    [menne_5_7_6]. *)
Theorem menne2012_5_7_6 (delta4 : R) (a : X) (rho : R) :
  let Ca := menne_cylinder T a rho (delta4 * rho)%:E in
  let base := metric_closed_ball (p a : Xm) rho in
  borel_set B -> menne_universally_measurable R X1 ->
  [/\ borel_set (menne_local_bad_set B Ca),
    menne_universally_measurable R (menne_base_defect_set pm B Ca base X1) &
    menne_universally_measurable R (menne_cylinder_defect_set pm B Ca base X1)].
Proof.
move=> Ca base borel_B measurable_X1.
have closed_Ca : closed Ca := @menne_cylinder_closed R m k T p q projections a rho (delta4 * rho).
have [? [? ?]] := @menne_5_7_6 R X Xm pm B Ca base X1 (@euclidean_metric_complete R (m + k))
  (@euclidean_metric_separable R (m + k)) (@metric_hausdorff R Xm) continuous_pm borel_B
  (closed_borel_set closed_Ca)
  (closed_borel_set (@metric_closed_ball_closed R _ _ _)) measurable_X1.
by split.
Qed.

End Parts16.

Section Proof57.
Variable R : realType.
Local Notation E m k := (R_n R (m + k)).
Local Notation G m k := (projection_grassmann R (m + k) m).
Local Notation Loc m k W :=
  (@metric_subset R (grassmann_bundle R (m + k) m)
    (@grassmann_bundle_point R (m + k) m @^-1` W)).
Local Notation omega m := (euclidean_unit_ball_volume R m).
Local Notation QQ k Q := (menne_multiple_point_space
  (inner_metric_space (@euclidean_inner_productP R k)) Q).

(** Source for [menne2012_5_7_of]: Menne (2012), Lemma 5.7(1)–(7),
    pp. 27–32. The statement [menne2012_5_7_statement] follows from
    Menne (2010), 3.11, Menne (2009), 2.5, Menne (2012), 3.14, and the
    constants γ of Menne (2010), 3.3. Direct formalisation. *)
Theorem menne2012_5_7_of :
  menne_3_11_statement R -> menne2009_2_5_statement R -> menne2012_3_14_statement R ->
  menne2012_isoperimetric_constants R -> menne2012_5_7_statement R.
Proof.
move=> h311 h25 h314 isoperimetric n Q L M delta1 delta2 delta3 delta4 delta5
  n_pos Q_pos L_pos M_ge1 hd1 hd2 hd3 hd4 /andP [d5_pos d5_le1].
have [d4_pos d4_le1] := andP hd4.
have [d2_pos d2_le1] := andP hd2.
have Q_ge1 : 1 <= Q%:R :> R by rewrite ler1n.
pose s := Num.sqrt ((1 + (delta4 / 4) ^+ 2)^-1).
have base_pos : 0 < 1 + (delta4 / 4) ^+ 2 by rewrite ltr_wpDr ?sqr_ge0.
have s_ge0 : 0 <= s := sqrtr_ge0 _.
have s_sq : s ^+ 2 = (1 + (delta4 / 4) ^+ 2)^-1 by rewrite sqr_sqrtr // invr_ge0 ltW.
have s_cone : 1 <= s ^+ 2 * (1 + (delta4 / 4) ^+ 2) by rewrite s_sq mulVf ?gt_eqF.
have base_gt1 : 1 < 1 + (delta4 / 4) ^+ 2 by rewrite ltrDl exprn_gt0 // divr_gt0.
have s_lt1 : s < 1 by rewrite -sqrtr1 ltr_sqrt ?ltr01 // (invf_lt1 base_pos).
have s_range : 0 <= s < 1 by rewrite s_ge0 s_lt1.
have M_ge0 : 0 <= M by lra.
pose Pm (m : nat) (e : R) := forall k (r : R) (h : \bar R) (T : G m k)
    (p : Hom (E m k) (R_n R m)) (q : Hom (E m k) (R_n R k))
    (V : set (Loc m k (menne_ball_union (menne_cylinder T 0 r h) (2 * r))) -> \bar R)
    (delta : R) (f : R_n R m -> QQ k Q),
  menne2012_5_7_hypotheses n Q M delta1 delta2 delta3 delta4 e p q V delta ->
  menne2012_f_requirement (local_varifold_weight V) p q
    (menne_cylinder T 0 r h `\` menne_3_15_bad_set (local_varifold_weight V)
      (@allard_local_total_first_variation R (m + k) m
        (menne_ball_union (menne_cylinder T 0 r h) (2 * r)) V)
      (menne_local_tilt T V) (menne_cylinder T 0 r h) r delta) r f ->
  menne2012_5_7_conclusion L delta4 p q V delta f.
have [e e_pos he] : exists2 e, 0 < e &
    forall m e', (0 < m)%N -> (m < n)%N -> 0 < e' <= e -> Pm m e'.
  apply: menne2012_uniform_epsilon=> m m_pos m_lt.
  pose k := (n - m)%N.
  have k_pos : (0 < k)%N by rewrite subn_gt0.
  have [gamma gamma_pos iso] := isoperimetric m k m_pos k_pos.
  have omega_pos : 0 < omega m := (euclidean_unit_ball_volumeE R m).2.
  pose bound := ((2 * gamma * m%:R)^-1) ^+ m / omega m.
  have bound_pos : 0 < bound.
    by rewrite divr_gt0 // exprn_gt0 // invr_gt0 !mulr_gt0 // ltr0n.
  pose delta5' := Num.min delta5 bound.
  have d5'_pos : 0 < delta5' by rewrite lt_min d5_pos bound_pos.
  have d5'_le1 : delta5' <= 1 by rewrite ge_min d5_le1.
  have d5'_bound : delta5' <= bound by rewrite ge_min lexx orbT.
  have [e314 [e314_pos h314e]] := h314 m k Q gamma L M delta1 delta2 delta3 delta4 delta5'
    m_pos k_pos Q_pos gamma_pos iso L_pos M_ge1 hd1 hd2 hd3 hd4
    (introT andP (conj d5'_pos d5'_le1)) d5'_bound.
  pose eta := Num.min (delta2 / 2) bound.
  have eta_pos : 0 < eta by rewrite lt_min bound_pos andbT divr_gt0.
  have eta_half : eta <= delta2 / 2 by rewrite ge_min lexx.
  have eta_d2 : eta < delta2 by apply: le_lt_trans eta_half _; lra.
  have eta_bound : eta <= bound by rewrite ge_min lexx orbT.
  have [ea [ea_pos threshold_a]] := menne_3_11_threshold_exists h311 k_pos m_pos
    (ltn0Sn Q) M_ge0 eta_pos s_range.
  have quarter : 0 < 1 / 4 :> R by lra.
  have [eb [eb_pos threshold_b]] := menne_3_11_threshold_exists h311 k_pos m_pos
    Q_pos M_ge0 quarter s_range.
  have Qn_pos : 0 < 4 * Q%:R * n%:R :> R by rewrite !mulr_gt0 // ltr0n.
  pose e_arith : R := (4 * Q%:R * n%:R)^-1.
  have e_arith_pos : 0 < e_arith by rewrite invr_gt0.
  pose e_m := Num.min (Num.min e314 ea) (Num.min (Num.min eb (2 * gamma)^-1)
    (Num.min e_arith 1)).
  exists e_m.
    rewrite !lt_min e314_pos ea_pos eb_pos e_arith_pos ltr01 /= andbT.
    by rewrite invr_gt0 mulr_gt0.
  move=> e' /andP [e'_pos e'_le] k' r h T p q V delta f hyp requirement.
  have k'_eq : k' = k.
    by case: hyp=> [[_ _ /eqP sum_n _ _] _ _ _ _]; rewrite /k -(eqP sum_n) addKn.
  subst k'.
  move: e'_le; rewrite !le_min=> /andP [/andP [e'_314 e'_a] /andP [/andP [e'_b e'_gamma]
    /andP [e'_arith e'_1]]].
  have hyp' := hyp.
  have [[_ _ sum_n r_pos h_pos] [h_big projections] [integral_V bounded_V]
    [_ mass_C _ mass_U] /andP [delta_pos delta_e']] := hyp'.
  have [null_N [borel_A borel_B height] lip tangent] :=
    h314e r h T p q V delta f (menne2012_5_7_hypotheses_mono e'_314 hyp) requirement.
  have delta_le1 : delta <= 1 by lra.
  have mn : m%:R <= n%:R :> R by rewrite ler_nat ltnW.
  have key : 4 * Q%:R * (m%:R * delta ^+ 2) <= 1.
    have h1 : delta * (4 * Q%:R * n%:R) <= 1.
      have := ler_wpM2r (ltW Qn_pos) (le_trans delta_e' e'_arith).
      by rewrite /e_arith mulVf ?gt_eqF.
    have h2 : m%:R * delta ^+ 2 <= n%:R * delta.
      have m0 : 0 <= m%:R :> R := ler0n _ _.
      have dd : delta ^+ 2 <= delta.
        by rewrite expr2 -[X in _ <= X]mulr1 ler_wpM2l // ltW.
      nra.
    have h3 : 4 * Q%:R * (m%:R * delta ^+ 2) <= 4 * Q%:R * (n%:R * delta).
      by apply: ler_wpM2l=> //; lra.
    lra.
  have md_ge0 : 0 <= m%:R * delta ^+ 2 by rewrite mulr_ge0 ?sqr_ge0.
  have c_half : 1 / 2 <= 1 - m%:R * delta ^+ 2 by nra.
  have c_Q : Q%:R - 1 / 2 <= (1 - m%:R * delta ^+ 2) * (Q%:R - 1 / 4) by nra.
  have finite_U : (local_varifold_weight V
      (menne_ball_union (menne_cylinder T 0%R r h) (2 * r)) < +oo)%E.
    by apply: le_lt_trans mass_U _; exact: ltry.
  have [measurable_X1 measurable_X2] :=
    menne2012_5_7_1_measurable projections Q_pos integral_V finite_U borel_A.
  rewrite /menne2012_5_7_conclusion.
  split; first by split.
  split; first by split.
  split.
    exact: (menne2012_5_7_3 projections h25 m_pos Q_pos r_pos integral_V bounded_V mass_U
      M_ge1 mass_C height (ltW d4_pos) gamma_pos iso delta_pos (le_trans delta_e' e'_a)
      (le_trans delta_e' e'_gamma) threshold_a eta_pos eta_d2 eta_bound s_ge0 s_cone).
  split; first exact: lip.
  split; first exact: tangent.
  move=> a rho; cbv zeta; move=> C_a rho_pos rho_r height_a.
  split.
    exact: (@menne2012_5_7_6 R m k Q r h T p q V delta projections delta4 a rho borel_B
      measurable_X1).
  move=> graph mass_Ca.
  have d4_range : 0 <= delta4 <= 1 by rewrite (ltW d4_pos) d4_le1.
  have delta_eb : delta <= eb by exact: le_trans delta_e' e'_b.
  exact: (menne2012_5_7_7 Q_pos projections integral_V delta_pos mass_U c_half borel_B
    measurable_X1 measurable_X2 null_N d4_range C_a rho_pos rho_r height_a bounded_V M_ge1
    delta_eb threshold_b s_ge0 s_cone c_Q requirement graph mass_Ca).
exists e; split=> // m k r h T p q V delta f hyp requirement.
have [[m_pos k_pos sum_n _ _] _ _ _ /andP [d_pos d_e]] := hyp.
have m_lt : (m < n)%N by rewrite -sum_n -[X in (X < _)%N]addn0 ltn_add2l.
by apply: (he m e)=> //; rewrite e_pos lexx.
Qed.

End Proof57.
