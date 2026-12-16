(** Menne (2012), Lemma 5.7(3), pp. 28 and 30: p[A ∩ {z : Θ^m(‖V‖, z) = Q}] ⊂ X_1.

    Menne's proof: let η = inf{δ_2/2, (2γ(m)m)^{-m}/α(m)}, consider z ∈ A
    with Θ^m(‖V‖, z) = Q and Z = A(p(z)), note that
    U(ξ − p^*(p(z)), r) ∩ {κ : |T(κ − ξ)| > s|κ − ξ|} ⊂ C(T, 0, r, h) for
    ξ ∈ Z, and apply 3.10 with Q, δ, d, r, t and f replaced by Q + 1, η,
    r, 2r, r and τ_{−p^*(p(z))}|Z to obtain
    Σ_{ξ ∈ Z} Θ_*^m(‖V‖, ξ) < Q + η; hence 3.4 implies (3).

    Here the argument is arranged as follows. If ξ ∈ A(p(z)) ∖ {z} had
    Θ^{*m}(‖V‖, ξ) > 0, then Menne (2009), 2.5 (the form of 3.4 used by
    Menne), would give Θ_*^m(‖V‖, ξ) ≥ (2γm)^{-m}/α(m) ≥ η
    ([menne_3_15_A_in_H]), so that Σ_{ξ ∈ Z} Θ_*^m(‖V‖, ξ) ≥ Q + η; then
    3.10 would give (Q + 1 − η) α(m) r^m ≤ ‖V‖(C(T, 0, r, h)) ≤
    (Q + 1 − δ_2) α(m) r^m, contradicting η < δ_2. Hence
    Θ^m(‖V‖, ξ) = 0 for ξ ∈ A(p(z)) ∖ {z}, and p(z) ∈ X_1.

    Divergences.
    (a) Correction of the proof (N1, divergence 5): 3.10 is applied with
        Z = A(p(z)) ∩ {ξ : Θ^{*m}(‖V‖, ξ) > 0} in place of A(p(z)). Lemma
        3.10 requires the smallness conditions on all balls B(ξ, ρ),
        0 < ρ < 2r, at the points ξ of Z ∩ spt ‖V‖; points of A with
        Θ^{*m}(‖V‖, ξ) = 0 need not satisfy them (B consists of points
        with positive upper density only). The cone inclusion uses the
        height bound of (2) at the points of Z, which is the corrected
        form of (2).
    (b) Menne normalises r = 1; here r is general, with d = t = r and
        radius 2r in 3.10.
    (c) The constants enter as hypotheses: γ > 0 with the inequality of
        Menne (2010), 3.3, δ ≤ (2γ)^{-1}, ε a number of 3.10 for
        (n, Q + 1, M, η, s) with δ ≤ ε, 0 < η < δ_2,
        η ≤ (2γm)^{-m}/α(m), and s^2 (1 + (δ_4/4)^2) ≥ 1; the height bound
        (2) and ‖V‖(C(T, 0, r, h)) ≤ (Q + 1 − δ_2) α(m) r^m are hypotheses. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerMetric InnerNorm Hom HomInner MetricClosedBalls CoveringFamilyUP MetricDensities
  PartialFunctionUP MeasureUP MeasureBasic MeasureSupport MeasureSupportLaws NonnegativeSum
  NonnegativeSumRestriction NonnegativeSumSupport EuclideanBallVolume ExtendedPositivePower
  MetricSubsetBackground EuclideanLebesgueDimensions PositiveRadiusLimits ExtendedRealBounds
  MetricDensityNumericalBounds.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement AllardLocalVarifoldOpenRestriction
  AllardLocalWeightRegularity.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements
  ApproximationStatement ApproximationPreliminaries DensityLowerBoundStatement
  Menne2009Statements.
From Menne2012 Require Import Lemma57Statement ProjectionPairGeometry Lemma57Geometry
  Lemma57ShiftedMass Approximation315Balls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [menne2012_upper_density_support]: Federer 2.2.1, p. 60,
    and 2.10.19, p. 181: if Θ^{*m}(μ, x) > 0, then x ∈ spt μ, since
    μ(U) = 0 for an open neighbourhood U of x would give
    μ(B(x, ρ)) = 0 for small ρ. Supporting lemma. *)
Lemma menne2012_upper_density_support (R : realType) (X : metricType R) (m : nat)
    (mu : set X -> \bar R) (x : X) :
  is_measure mu -> (0 < upper_metric_density m mu x)%E -> measure_support mu x.
Proof.
move=> measure_mu positive.
apply/(measure_support_positive_neighborhood measure_mu (measure_support_specification mu)).
move=> W open_W Wx.
have hnb : nbhs x W by rewrite openE in open_W; exact: open_W x Wx.
have [d d_pos sub_W] := (metricType_numDomainType.nbhs_mdistP x _).1 hnb.
rewrite lt_neqAle (measure_nonnegative measure_mu) andbT; apply/eqP=> null_W.
move: positive; apply/negP; rewrite -leNgt.
apply: le_trans (positive_radius_upper_le_level _ d_pos) _.
apply: extended_real_sup_least=> _ [t [/andP [t_pos t_d] ->]].
rewrite /metric_ball_density.
have -> : mu (metric_closed_ball x t) = 0%E.
  apply/eqP; rewrite eq_le (measure_nonnegative measure_mu) andbT null_W.
  apply: (measure_mono measure_mu)=> y hy; apply: sub_W.
  exact: le_lt_trans hy t_d.
by rewrite mul0e.
Qed.

Section Part3.
Variables (R : realType) (m k Q : nat) (M s epsilon gamma eta delta2 delta4 : R).
Local Notation E := (R_n R (m + k)).
Local Notation P := (@euclidean_inner_productP R (m + k)).
Local Notation X := (inner_metric_space P).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N := (inner_norm P).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Nk := (inner_norm (@euclidean_inner_productP R k)).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Ball := (@metric_closed_ball R _).
Local Notation omega := (euclidean_unit_ball_volume R m).
Variables (r : R) (h : \bar R) (T : G) (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Local Notation Tm := (set_val T : Hom E E).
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
Local Notation pm := (fun z : X => (p z : Xm)).
Hypothesis projections : menne_3_14_projections T p q.

(** Source for [menne2012_5_7_cone_flat]: Menne (2012), proof of 5.7(3)
    and (7), pp. 30–31: if 0 ≤ s, 1 ≤ s^2 (1 + (δ_4/4)^2) and
    |T(y − ξ)| > s|y − ξ|, then |q(y − ξ)| ≤ (δ_4/4) |p(y − ξ)|.
    Supporting lemma. *)
Lemma menne2012_5_7_cone_flat (xi y : X) :
  0 <= s -> 1 <= s ^+ 2 * (1 + (delta4 / 4) ^+ 2) -> 0 <= delta4 ->
  s * N (y - xi) < N (Tm (y - xi)) -> Nk (q (y - xi)) <= delta4 / 4 * Nm (p (y - xi)).
Proof.
move=> s0 s_cone d0 y_cone.
have [hT _ hN] := menne_projection_norms projections (y - xi).
rewrite hT in y_cone.
have n0 := inner_norm_nonnegative P (y - xi).
have p0 := inner_norm_nonnegative (@euclidean_inner_productP R m) (p (y - xi)).
have q0 := inner_norm_nonnegative (@euclidean_inner_productP R k) (q (y - xi)).
have c0 : 0 <= delta4 / 4 by rewrite divr_ge0.
have s_pos : 0 < s.
  rewrite lt_def s0 andbT; apply/negP=> /eqP s_zero.
  by move: s_cone; rewrite s_zero expr0n /= mul0r ler10.
have sq : (s * N (y - xi)) ^+ 2 <= Nm (p (y - xi)) ^+ 2.
  by rewrite lerXn2r ?nnegrE ?mulr_ge0 // ltW.
rewrite exprMn hN in sq.
have e1 : Nm (p (y - xi)) ^+ 2 <=
    Nm (p (y - xi)) ^+ 2 * (s ^+ 2 * (1 + (delta4 / 4) ^+ 2)).
  by rewrite -[X in X <= _]mulr1; apply: ler_wpM2l; [exact: sqr_ge0 | exact: s_cone].
have h1 : s ^+ 2 * Nk (q (y - xi)) ^+ 2 <= s ^+ 2 * (delta4 / 4 * Nm (p (y - xi))) ^+ 2.
  rewrite exprMn; nra.
have s2 : 0 < s ^+ 2 by exact: exprn_gt0.
rewrite ler_pM2l // in h1.
rewrite leNgt; apply/negP=> big.
have big2 : (delta4 / 4 * Nm (p (y - xi))) ^+ 2 < Nk (q (y - xi)) ^+ 2.
  have cp0 : 0 <= delta4 / 4 * Nm (p (y - xi)) by exact: mulr_ge0.
  nra.
lra.
Qed.

(** Source for [menne2012_5_7_axis_cone]: Menne (2012), proof of 5.7(3),
    p. 30: if p(ξ) = x, |x| ≤ r, p(v) = −x, |q(ξ)| ≤ h − δ_4 r, 0 ≤ s and
    1 ≤ s^2 (1 + (δ_4/4)^2), then
    U(ξ + v, r) ∩ {κ : |T(κ − ξ)| > s|κ − ξ|} ⊂ C(T, 0, r, h).
    Supporting lemma. *)
Lemma menne2012_5_7_axis_cone (xi v : X) (x : Xm) :
  0 <= s -> 1 <= s ^+ 2 * (1 + (delta4 / 4) ^+ 2) -> 0 <= delta4 ->
  p xi = x -> Nm x <= r -> p v = - x -> ((Nk (q xi))%:E <= h - (delta4 * r)%:E)%E ->
  menne_cone_part T s xi (xi + v) r `<=` C.
Proof.
move=> s0 s_cone d0 p_xi x_r p_v height y [y_ball y_cone].
apply/(menne_cylinder_projections projections); rewrite subr0.
have p_y : p y = p (y - (xi + v)) by rewrite linearB linearD /= p_xi p_v subrr subr0.
have py_r : Nm (p y) < r.
  rewrite p_y; apply: le_lt_trans (menne_projection_contract projections _).1 _.
  by move: y_ball; rewrite inner_metric_distanceE euclidean_normB.
split; first exact: ltW.
have q_bound := menne2012_5_7_cone_flat s0 s_cone d0 y_cone.
have p_bound : Nm (p (y - xi)) <= 2 * r.
  have -> : p (y - xi) = p y + - x by rewrite linearB /= p_xi.
  apply: le_trans (euclidean_norm_triangle _ _) _.
  by rewrite inner_normN; lra.
have q_y : Nk (q y) <= Nk (q xi) + delta4 * r.
  have -> : q y = q (y - xi) + q xi by rewrite -linearD /= subrK.
  apply: le_trans (euclidean_norm_triangle _ _) _.
  have : delta4 / 4 * Nm (p (y - xi)) <= delta4 / 4 * (2 * r) by rewrite ler_wpM2l // divr_ge0.
  have : 0 <= delta4 * r by apply: mulr_ge0=> //; have := inner_norm_nonnegative
    (@euclidean_inner_productP R m) x; lra.
  lra.
apply: le_trans (_ : (Nk (q xi))%:E + (delta4 * r)%:E <= h)%E.
  by rewrite -EFinD lee_fin.
by apply: le_trans (leeD height (lexx (delta4 * r)%:E)) _; rewrite subeK.
Qed.

(** Source for [menne2012_5_7_3]: Menne (2012), Lemma 5.7(3), p. 28, and
    its proof, p. 30: p[A ∩ {z : Θ^m(‖V‖, z) = Q}] ⊂ X_1, under the
    hypotheses on the constants listed in the header. Direct
    formalisation with the correction (a) of the header. *)
Theorem menne2012_5_7_3 :
  menne2009_2_5_statement R -> (0 < m)%N -> (0 < Q)%N -> 0 < r ->
  is_local_integral_varifold V -> menne_locally_bounded_variation V ->
  (mu U <= (M * omega * r ^+ m)%:E)%E -> 1 <= M ->
  (mu C <= ((Q%:R + 1 - delta2) * omega * r ^+ m)%:E)%E ->
  menne2012_height_bound mu q A h (delta4 * r) -> 0 <= delta4 ->
  0 < gamma -> menne_3_3_isoperimetric_property m k gamma ->
  0 < delta -> delta <= epsilon -> delta <= (2 * gamma)^-1 ->
  menne_3_11_threshold k m Q.+1 M eta s epsilon ->
  0 < eta -> eta < delta2 -> eta <= ((2 * gamma * m%:R)^-1) ^+ m / omega ->
  0 <= s -> 1 <= s ^+ 2 * (1 + (delta4 / 4) ^+ 2) ->
  pm @` (A `&` [set z | partial_function_graph (metric_density m mu) z (Q%:R)%:E]) `<=` X1.
Proof.
move=> h25 m_pos Q_pos r_pos integral_V bounded_V mass_U M_ge1 mass_C height d4 gamma_pos iso
  delta_pos delta_eps delta_gamma threshold eta_pos eta_d2 eta_gamma s_ge0 s_cone
  _ [z0 [Az0 dens_z0] <-].
have is_V := integral_V.1.
have measure_mu := allard_local_weight_is_measure is_V.
have [Cz0 notBz0] := Az0.
have upper_z0 : upper_metric_density m mu z0 = (Q%:R)%:E := dens_z0.1.
have omega_pos : 0 < omega := (@euclidean_unit_ball_volumeE R m).2.
have densities_ge0 z := @metric_densities_nonnegative _ _ m mu z measure_mu.
have support z : (0 < upper_metric_density m mu z)%E -> measure_support mu z.
  exact: menne2012_upper_density_support measure_mu.
pose delta5 := ((2 * gamma * m%:R)^-1) ^+ m / omega.
(* Lower density bound at the good points, from Menne (2009), 2.5. *)
have lower_bound z : A z -> (0 < upper_metric_density m mu z)%E ->
    (eta%:E <= lower_metric_density m mu z)%E.
  move=> [Cz notBz] positive_z.
  have := @menne_3_15_A_in_H R m k C r T V delta integral_V bounded_V gamma delta delta5 z
    h25 m_pos r_pos gamma_pos iso delta_pos (lexx _) delta_gamma (lexx _) Cz notBz
    positive_z (support z positive_z).
  move=> [_ [_ [_ ball_mass]]].
  have r2 : 0 < 2 * r by rewrite mulr_gt0.
  apply: le_trans (_ : delta5%:E <= _)%E; first by rewrite lee_fin.
  apply: le_trans (positive_radius_lower_ge_level _ r2).
  apply: extended_real_inf_greatest=> _ [t [/andP [t0 t_r] ->]].
  have d0 : 0 < omega * t ^+ m := metric_ball_density_denominator_positive m t0.
  rewrite /metric_ball_density inver (gt_eqF d0).
  have -> : delta5%:E = ((delta5 * omega * t ^+ m) / (omega * t ^+ m))%:E.
    by rewrite -(mulrA delta5) mulfK ?gt_eqF.
  rewrite EFinM; apply: lee_wpmul2r; first by rewrite lee_fin invr_ge0 ltW.
  by apply: ball_mass; rewrite t0 t_r.
(* The points of A(p(z0)) other than z0 have density zero. *)
have zero_other xi : menne2012_fibre p A (p z0) xi -> xi <> z0 ->
    upper_metric_density m mu xi = 0%E.
  move=> [Axi pxi] xi_z0.
  apply/eqP; rewrite eq_le (densities_ge0 xi).2 andbT leNgt; apply/negP=> positive_xi.
  pose Z := menne2012_fibre p A (p z0) `&` [set z | (0 < upper_metric_density m mu z)%E].
  have Zz0 : Z z0 by split; [by split | by rewrite /= upper_z0 lte_fin ltr0n].
  have Zxi : Z xi by [].
  pose W' := menne_ball_union Z (2 * r).
  have Z_C : Z `<=` C by move=> z [[[Cz _] _] _].
  have sub_W' : W' `<=` U := menne_ball_union_mono Z_C.
  have open_W' : open W' := @menne_ball_union_open R m k Z (2 * r).
  pose V' := @allard_local_open_restrict R (m + k) m U W' V.
  have weight_agree S : S `<=` W' -> local_varifold_weight V' S = mu S.
    exact: allard_local_open_restrict_weight_agree.
  have ball_W' x s' : Z x -> s' < 2 * r -> Ball x s' `<=` W'.
    by move=> Zx hs y hy; exists x=> //; exact: le_lt_trans hy hs.
  have densities x : Z x ->
      upper_metric_density m (local_varifold_weight V') x = upper_metric_density m mu x /\
      lower_metric_density m (local_varifold_weight V') x = lower_metric_density m mu x.
    move=> Zx; apply: (metric_densities_local_congr m (d := 2 * r)).
      by rewrite mulr_gt0.
    by move=> s' /andP [_ hs]; apply: weight_agree; exact: ball_W'.
  have [pis pisP] := menne_projection_adjoint projections.
  pose v := pis (- p z0).
  have [p_v T_v N_v] := pisP (- p z0).
  have pz0_r : Nm (p z0) <= r.
    by have [+ _] := (menne_cylinder_projections projections 0 z0 r h).1 Cz0; rewrite subr0.
  have v_r : N v <= r by rewrite N_v inner_normN.
  have shift_x x : x + v - x = v by rewrite addrC addKr.
  have shift_xy x y : (y + v) - (x + v) = y - x by rewrite opprD addrACA subrr addr0.
  have cone_sub : \bigcup_(x in Z) menne_cone_part T s x (x + v) r `<=` C `&` W'.
    move=> y [x Zx cone_y].
    have [[Ax px] positive_x] := Zx.
    split.
      apply: (menne2012_5_7_axis_cone s_ge0 s_cone d4 px pz0_r p_v _ cone_y).
      exact: height x Ax (support x positive_x) positive_x.
    exists x=> //; rewrite /metric_open_ball /=.
    have := metric_triangle x (x + v) y.
    rewrite [mdist x (x + v)]inner_metric_distanceE euclidean_normB shift_x.
    have [y_ball _] := cone_y.
    have y_ball' : mdist (x + v) y < r := y_ball.
    move=> tri; apply: le_lt_trans tri _.
    have : N v + mdist (x + v) y < r + r by apply: ler_ltD.
    by lra.
  have sum_bound : (((Q.+1)%:R - 1 + eta)%:E <=
      nonnegative_sum Z (lower_metric_density m (local_varifold_weight V')))%E.
    have -> : nonnegative_sum Z (lower_metric_density m (local_varifold_weight V')) =
        nonnegative_sum Z (lower_metric_density m mu).
      by apply: nonnegative_sum_ext=> z Zz; rewrite (densities z Zz).2.
    rewrite (nonnegative_sum_split [set z0] (fun z _ => (densities_ge0 z).1)).
    have -> : Z `&` [set z0] = [set z0].
      by apply/seteqP; split=> [z [] // | z ->].
    rewrite nonnegative_sum_singleton ?(densities_ge0 z0).1 // dens_z0.2.
    have xi_rest : [set xi] `<=` Z `\` [set z0] by move=> z ->; split.
    apply: le_trans (leeD (lexx _) (nonnegative_sum_subset _ xi_rest)).
    rewrite nonnegative_sum_singleton ?(densities_ge0 xi).1 //.
    apply: le_trans (_ : (Q%:R)%:E + eta%:E <= _)%E.
      by rewrite -EFinD lee_fin mulrSr; lra.
    by apply: leeD; [exact: lexx | exact: lower_bound].
  have mass x : Z x -> measure_support (local_varifold_weight V') x ->
      (local_varifold_weight V' (metric_open_ball x (2 * r)) <=
        (M * omega * (2 * r) ^+ m)%:E)%E.
    move=> Zx _; rewrite weight_agree; last by move=> y hy; exists x.
    have ball_U : metric_open_ball x (2 * r) `<=` U by move=> y hy; exists x=> //; exact: Z_C.
    apply: le_trans (measure_mono measure_mu ball_U) _.
    apply: le_trans mass_U _; rewrite lee_fin.
    apply: ler_wpM2l; first by apply: mulr_ge0; [lra | exact: ltW].
    have two : 1 <= (2 : R) ^+ m by rewrite exprn_ege1 // ler1n.
    by rewrite exprMn ler_peMl // exprn_ge0 // ltW.
  have good x rho' : Z x -> measure_support (local_varifold_weight V') x -> 0 < rho' < 2 * r ->
      menne_good_ball (local_varifold_weight V')
        (@allard_local_total_first_variation R (m + k) m W' V')
        (menne_local_tilt T V') epsilon x rho'.
    move=> Zx _ /andP [rho'_pos rho'_lt].
    have B_sub := ball_W' x rho' Zx rho'_lt.
    rewrite /menne_good_ball !(weight_agree _ B_sub).
    rewrite (allard_local_open_restrict_variation sub_W' open_W' is_V B_sub).
    rewrite (menne_open_restrict_tilt open_W' T is_V B_sub).
    have [[[Cx notBx] px] positive_x] := Zx.
    have delta_eps' : (delta%:E <= epsilon%:E)%E by rewrite lee_fin.
    split.
      rewrite leNgt; apply/negP=> bad; apply: notBx; split=> //; split=> //; left.
      exists rho'; split; first by rewrite rho'_pos.
      apply: le_lt_trans bad; apply: lee_wpmul2r=> //.
      exact: extended_positive_power_nonnegative.
    rewrite leNgt; apply/negP=> bad; apply: notBx; split=> //; split=> //; right.
    exists rho'; split; first by rewrite rho'_pos.
    apply: le_lt_trans bad; apply: lee_wpmul2r=> //.
    exact: (measure_nonnegative measure_mu).
  have flat x y : Z x -> Z y -> N (Tm (y - x)) <= s * N (y - x).
    move=> [[_ px] _] [[_ py] _].
    have [-> _ _] := menne_projection_norms projections (y - x).
    rewrite linearB /= px py subrr inner_norm0.
    by apply: mulr_ge0=> //; exact: inner_norm_nonnegative.
  have flat_f x y : Z x -> Z y -> N (Tm ((y + v) - (x + v))) <= s * N ((y + v) - (x + v)).
    by move=> Zx Zy; rewrite shift_xy; exact: flat.
  have offset x : Z x -> N (x + v - x) <= r /\ Tm (x + v - x) = x + v - x.
    by move=> _; rewrite shift_x; split; [exact: v_r | exact: T_v].
  have r_M : r <= M * r by rewrite ler_peMl // ltW.
  have rr : r + r <= 2 * r by lra.
  have result := threshold Z T r (2 * r) r (fun z => z + v) V' flat flat_f offset (ltW r_pos)
    (mulr_gt0 (ltr0n _ 2) r_pos) r_pos r_M rr
    (allard_local_open_restrict_integral sub_W' open_W' integral_V)
    (menne_open_restrict_bounded_variation sub_W' open_W' is_V bounded_V) sum_bound mass good.
  have cone_W' : \bigcup_(x in Z) menne_cone_part T s x (x + v) r `<=` W'.
    by move=> y hy; exact: (cone_sub y hy).2.
  rewrite (weight_agree _ cone_W') in result.
  have w_pos : 0 < omega * r ^+ m by rewrite mulr_gt0 // exprn_gt0.
  have cone_C : \bigcup_(x in Z) menne_cone_part T s x (x + v) r `<=` C.
    by move=> y hy; exact: (cone_sub y hy).1.
  have := le_trans result (le_trans (measure_mono measure_mu cone_C) mass_C).
  by rewrite lee_fin mulrSr -!mulrA ler_pM2r //; lra.
have fibre_z0 : menne2012_fibre p A (p z0) z0 by [].
split.
  rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
  by have [+ _] := (menne_cylinder_projections projections 0 z0 r h).1 Cz0; rewrite subr0.
split.
  have -> : nonnegative_sum (menne2012_fibre p A (p z0)) (upper_metric_density m mu) =
      upper_metric_density m mu z0.
    apply: nonnegative_sum_single_support fibre_z0 _ _.
      by rewrite upper_z0 lee_fin ler0n.
    by move=> x fx /eqP; exact: zero_other.
  exact: upper_z0.
move=> z fz.
case: (pselect (z = z0))=> [-> | z_z0]; first by exists Q.
exists 0%N; split; first by rewrite zero_other.
apply/eqP; rewrite eq_le (densities_ge0 z).1 andbT.
apply: le_trans (positive_radius_limits_ordered _) _.
by change (upper_metric_density m mu z <= 0)%E; rewrite zero_other.
Qed.

End Part3.
