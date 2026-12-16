(** Menne (2012), proof of Lemma 5.7(7), pp. 31–32: the application of
    3.10 (Menne (2010), Lemma 3.11, [menne_3_11_statement]) in the proof of
    the assertion on the balls B(ζ, t).

    Suppose B(ζ, t) ⊂ B(p(a), ρ), 0 < t ≤ ρ ≤ r, η ∈ X_1 ∩ B(ζ, t) and
    graph_Q f|B(p(a), ρ) ⊂ C(T, a, ρ, δ_4 ρ/2). Let
    Z = A(η) ∩ {ξ : Θ^{*m}(‖V‖, ξ) > 0} and v = p^*(ζ − η). For ξ ∈ Z the
    density Θ^m(‖V‖, ξ) = Θ^0(‖f(η)‖, q(ξ)) is positive, hence
    q(ξ) ∈ spt f(η) and |q(ξ − a)| ≤ δ_4 ρ/2; therefore
    U(ξ + v, t) ∩ {κ : |T(κ − ξ)| > s|κ − ξ|} ⊂
    C(T, a, ρ, δ_4 ρ) ∩ p^{-1}[B(ζ, t)] by [menne2012_5_7_cone_inclusion].
    Lemma 3.11 applied to the restriction of V to ⋃_{ξ ∈ Z} U(ξ, 2r), with
    δ, X, d, r, t and f replaced by 1/4, Z, t, 2r, t and τ_v, yields

      (Q − 1/4) α(m) t^m ≤ ‖V‖(C(T, a, ρ, δ_4 ρ) ∩ p^{-1}[B(ζ, t)]).

    The hypotheses of 3.11 hold: p(ξ) = η for ξ ∈ Z, so |T(ξ' − ξ)| = 0
    for ξ, ξ' ∈ Z; Σ_{ξ ∈ Z} Θ^m(‖V‖, ξ) = Σ_{ξ ∈ A(η)} Θ^m(‖V‖, ξ) = Q;
    ‖V‖(U(ξ, 2r)) ≤ ‖V‖(U) ≤ M α(m) r^m ≤ M α(m) (2r)^m; and, since ξ ∈ A
    with Θ^{*m}(‖V‖, ξ) > 0, no ball B(ξ, ρ') with 0 < ρ' < 2r is a bad
    ball for δ ≤ ε_{3.10}(n, Q, M, 1/4, s).

    [menne_3_11_threshold] is the property of the number ε in
    [menne_3_11_statement]. Divergence: Menne takes η ∈ U(ζ, t) and
    d = t; here η ∈ B(ζ, t), which suffices for |ζ − η| ≤ d = t. Menne
    normalises r = 1 and takes r_{3.10} = 2; here r_{3.10} = 2r. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerMetric InnerNorm Hom HomInner MetricClosedBalls CoveringFamilyUP MetricDensities
  PartialFunctionUP MeasureUP MeasureBasic MeasureSupport NonnegativeSum
  NonnegativeSumRestriction NonnegativeSumSupport EuclideanBallVolume ExtendedPositivePower
  MetricSubsetBackground EuclideanLebesgueDimensions.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement AllardLocalVarifoldOpenRestriction
  AllardLocalWeightRegularity.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements
  ApproximationStatement ApproximationPreliminaries.
From Menne2012 Require Import Lemma57Statement ProjectionPairGeometry Lemma57Geometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Threshold311.
Variable R : realType.
Local Notation E n m := (R_n R (n + m)).
Local Notation P n m := (@euclidean_inner_productP R (n + m)).
Local Notation X n m := (inner_metric_space (P n m)).
Local Notation G n m := (projection_grassmann R (n + m) n).
Local Notation L n m W :=
  (@metric_subset R (grassmann_bundle R (n + m) n)
    (@grassmann_bundle_point R (n + m) n @^-1` W)).
Local Notation N n m := (inner_norm (P n m)).
Local Notation omega n := (euclidean_unit_ball_volume R n).

(** Source for [menne_3_11_threshold]: Menne (2010), Lemma 3.11, p. 384:
    the property of the number ε of the lemma for given m, n, Q, M, δ and
    s, as in [menne_3_11_statement]. Definition. *)
Definition menne_3_11_threshold (m n Q : nat) (M delta s epsilon : R) : Prop :=
  forall (Xs : set (X n m)) (T : G n m) (d r t : R) (f : E n m -> E n m)
      (V : set (L n m (menne_ball_union Xs r)) -> \bar R),
    let W := menne_ball_union Xs r in
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R (n + m) n W V in
    let tilt := menne_local_tilt T V in
    let Tm := (set_val T : Hom (E n m) (E n m)) in
    (forall x y, Xs x -> Xs y -> N n m (Tm (y - x)) <= s * N n m (y - x)) ->
    (forall x y, Xs x -> Xs y -> N n m (Tm (f y - f x)) <= s * N n m (f y - f x)) ->
    (forall x, Xs x -> N n m (f x - x) <= d /\ Tm (f x - x) = f x - x) ->
    0 <= d -> 0 < r -> 0 < t -> d <= M * t -> d + t <= r ->
    is_local_integral_varifold V -> menne_locally_bounded_variation V ->
    (((Q%:R - 1 + delta)%:E <= nonnegative_sum Xs (lower_metric_density n mu))%E) ->
    (forall x, Xs x -> measure_support mu x ->
      (mu (metric_open_ball x r) <= (M * omega n * r ^+ n)%:E)%E) ->
    (forall x rho, Xs x -> measure_support mu x -> 0 < rho < r ->
      menne_good_ball mu variation tilt epsilon x rho) ->
    (((Q%:R - delta) * omega n * t ^+ n)%:E <=
      mu (\bigcup_(x in Xs) menne_cone_part T s x (f x) t))%E.

(** Source for [menne_3_11_threshold_exists]: Menne (2010), Lemma 3.11,
    p. 384: under [menne_3_11_statement] there is a positive number with
    [menne_3_11_threshold]. Supporting lemma. *)
Lemma menne_3_11_threshold_exists : menne_3_11_statement R ->
  forall (m n Q : nat) (M delta s : R),
    (0 < m)%N -> (0 < n)%N -> (0 < Q)%N -> 0 <= M -> 0 < delta -> 0 <= s < 1 ->
  exists epsilon : R, 0 < epsilon /\ menne_3_11_threshold m n Q M delta s epsilon.
Proof. by move=> H m n Q M delta s hm hn hQ hM hd hs; exact: H. Qed.

End Threshold311.

Section Lemma57ShiftedMass.
Variables (R : realType) (m k Q : nat) (M s epsilon : R).
Local Notation E := (R_n R (m + k)).
Local Notation P := (@euclidean_inner_productP R (m + k)).
Local Notation X := (inner_metric_space P).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Xk := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation N := (inner_norm P).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Nk := (inner_norm (@euclidean_inner_productP R k)).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Ball := (@metric_closed_ball R _).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation QQ := (menne_multiple_point_space Xk Q).
Variables (r : R) (h : \bar R) (T : G) (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Local Notation Tm := (set_val T : Hom E E).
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
Local Notation pm := (fun z : X => (p z : Xm)).
Variables (delta4 : R) (a : X) (rho : R).
Local Notation Ca := (menne_cylinder T a rho (delta4 * rho)%:E).
Local Notation base := (metric_closed_ball (p a : Xm) rho).
Variables (zeta eta : Xm) (t : R).

(** Source for [menne2012_5_7_shifted_mass]: Menne (2012), proof of
    5.7(7), pp. 31–32: (Q − 1/4) α(m) t^m ≤
    ‖V‖(C(T, a, ρ, δ_4 ρ) ∩ p^{-1}[B(ζ, t)]) from 3.10, for
    η ∈ X_1 ∩ B(ζ, t) and B(ζ, t) ⊂ B(p(a), ρ). *)
Theorem menne2012_5_7_shifted_mass :
  menne_3_14_projections T p q -> is_local_integral_varifold V ->
  menne_locally_bounded_variation V ->
  (mu U <= (M * omega * r ^+ m)%:E)%E -> 1 <= M ->
  0 < delta -> delta <= epsilon -> menne_3_11_threshold k m Q M (1 / 4) s epsilon ->
  0 <= s -> 1 <= s ^+ 2 * (1 + (delta4 / 4) ^+ 2) -> 0 <= delta4 ->
  menne2012_f_requirement mu p q A r f ->
  menne2012_graph_in_cylinder p q X1 f base (menne_cylinder T a rho (delta4 * rho / 2)%:E) ->
  rho <= r -> 0 < t -> t <= rho -> Ball zeta t `<=` base -> X1 eta -> Ball zeta t eta ->
  (((Q%:R - 1 / 4) * omega * t ^+ m)%:E <= mu (Ca `&` pm @^-1` Ball zeta t))%E.
Proof.
move=> projections integral_V bounded_V mass_U M_ge1 delta_pos delta_eps threshold s_ge0
  s_cone delta4_ge0 f_req graph rho_r t_pos t_rho ball_base X1_eta eta_ball.
have is_V := integral_V.1.
have measure_mu := allard_local_weight_is_measure is_V.
have r_pos : 0 < r by apply: lt_le_trans rho_r; exact: lt_le_trans t_rho.
have [pis pisP] := menne_projection_adjoint projections.
pose v := pis (zeta - eta).
have [p_v T_v N_v] := pisP (zeta - eta).
have zeta_eta : Nm (zeta - eta) <= t by move: eta_ball; rewrite /metric_closed_ball /=
  inner_metric_distanceE.
have v_t : N v <= t by rewrite N_v.
pose Z := menne2012_fibre p A eta `&` [set z | (0 < upper_metric_density m mu z)%E].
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
have shift_x x : x + v - x = v by rewrite addrC addKr.
have shift_xy x y : (y + v) - (x + v) = y - x by rewrite opprD addrACA subrr addr0.
have cone_sub : \bigcup_(x in Z) menne_cone_part T s x (x + v) t `<=`
    (Ca `&` pm @^-1` Ball zeta t) `&` W'.
  move=> y [x Zx cone_y].
  have [[[Cx notBx] px] positive_x] := Zx.
  split.
    apply: (menne2012_5_7_cone_inclusion projections s_ge0 s_cone delta4_ge0 t_rho _
      ball_base px p_v _ cone_y).
      by rewrite /metric_closed_ball /= in eta_ball.
    have graph_x := f_req eta x X1_eta (conj (conj Cx notBx) px).
    have support : menne_qpoint_support (f eta) (q x : Xk).
      rewrite /menne_qpoint_support /= lt0n; apply/negP=> /eqP zero.
      have positive' : (0 < upper_metric_density m mu x)%E := positive_x.
      by move: positive'; rewrite graph_x.1 zero /= ltxx.
    have := graph eta (q x) X1_eta (ball_base _ eta_ball) support x px erefl.
    move/(menne_cylinder_projections projections)=> [_ hq].
    by rewrite lee_fin in hq.
  exists x=> //; rewrite /metric_open_ball /=.
  have := metric_triangle x (x + v) y.
  rewrite [mdist x (x + v)]inner_metric_distanceE euclidean_normB shift_x.
  have [y_ball _] := cone_y.
  have y_ball' : mdist (x + v) y < t := y_ball.
  have rt : t + t <= 2 * r by have := le_trans t_rho rho_r; lra.
  move=> tri; apply: le_lt_trans tri _.
  have : N v + mdist (x + v) y < t + t by apply: ler_ltD.
  move=> lt; exact: lt_le_trans lt rt.
have sum_Z : nonnegative_sum Z (lower_metric_density m (local_varifold_weight V')) =
    (Q%:R)%:E.
  have [_ [sum_Q natural]] := X1_eta.
  have nonneg z : menne2012_fibre p A eta z -> (0 <= upper_metric_density m mu z)%E.
    by move=> fz; have [j [upper_j _]] := natural z fz; rewrite upper_j lee_fin ler0n.
  rewrite -sum_Q (nonnegative_sum_split
    [set z | (0 < upper_metric_density m mu z)%E] nonneg).
  rewrite [X in (_ + X)%E]nonnegative_sum_zero ?adde0.
    apply: nonnegative_sum_ext=> z Zz.
    have [j [upper_j lower_j]] := natural z Zz.1.
    by rewrite (densities z Zz).2 lower_j upper_j.
  move=> z [fz not_positive].
  apply/eqP; rewrite eq_le nonneg // andbT.
  by rewrite leNgt; apply/negP.
have mass x : Z x -> measure_support (local_varifold_weight V') x ->
    (local_varifold_weight V' (metric_open_ball x (2 * r)) <=
      (M * omega * (2 * r) ^+ m)%:E)%E.
  move=> Zx _; rewrite weight_agree; last by move=> y hy; exists x.
  have ball_U : metric_open_ball x (2 * r) `<=` U by move=> y hy; exists x=> //; exact: Z_C.
  apply: le_trans (measure_mono measure_mu ball_U) _.
  apply: le_trans mass_U _; rewrite lee_fin.
  have omega_pos := (@euclidean_unit_ball_volumeE R m).2.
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
have Q_bound : (((Q%:R : R) - 1 + 1 / 4)%:E <=
    nonnegative_sum Z (lower_metric_density m (local_varifold_weight V')))%E.
  by rewrite sum_Z lee_fin; lra.
have flat x y : Z x -> Z y -> N (Tm (y - x)) <= s * N (y - x).
  move=> [[_ px] _] [[_ py] _].
  have [-> _ _] := menne_projection_norms projections (y - x).
  rewrite linearB /= px py subrr inner_norm0.
  by apply: mulr_ge0=> //; exact: inner_norm_nonnegative.
have flat_f x y : Z x -> Z y -> N (Tm ((y + v) - (x + v))) <= s * N ((y + v) - (x + v)).
  by move=> Zx Zy; rewrite shift_xy; exact: flat.
have offset x : Z x -> N (x + v - x) <= t /\ Tm (x + v - x) = x + v - x.
  by move=> _; rewrite shift_x; split; [exact: v_t | exact: T_v].
have t_M : t <= M * t by rewrite ler_peMl // ltW.
have rt : t + t <= 2 * r by have := le_trans t_rho rho_r; lra.
have result := threshold Z T t (2 * r) t (fun z => z + v) V' flat flat_f offset (ltW t_pos)
  (mulr_gt0 (ltr0n _ 2) r_pos) t_pos t_M rt
  (allard_local_open_restrict_integral sub_W' open_W' integral_V)
  (menne_open_restrict_bounded_variation sub_W' open_W' is_V bounded_V) Q_bound mass good.
have cone_W' : \bigcup_(x in Z) menne_cone_part T s x (x + v) t `<=` W'.
  by move=> y hy; exact: (cone_sub y hy).2.
rewrite (weight_agree _ cone_W') in result.
apply: le_trans result _; apply: (measure_mono measure_mu).
by move=> y hy; exact: (cone_sub y hy).1.
Qed.

End Lemma57ShiftedMass.
