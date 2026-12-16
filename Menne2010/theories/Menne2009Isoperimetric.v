(** Menne (2009), “Some applications of the isoperimetric inequality for
    integral varifolds”, Adv. Calc. Var. 2, Theorem 2.2, p. 255, and the
    number γ_n of Menne (2010), Definition 3.3, p. 380.

    Menne proves 2.2 by “a slight modification of [Simon, Lemma 18.7,
    Theorem 18.6]”. The proof here follows Simon (1983), 18.6, with the
    modified calculus lemma [simon_18_7] of SimonCalculusLemma.v and the
    linear monotonicity inequality [simon_monotonicity] of
    SimonMonotonicity.v; the model proof is thm:michael-simon of the
    lecture script lecture10.tex, which applies the 5r covering theorem
    (Federer 2.8.4–2.8.6 with τ = 2) instead of the Besicovitch covering
    theorem.

    Let μ be a rectifiable n varifold in R^{n+m} with μ(R^{n+m}) = M < ∞
    and ‖δμ‖(R^{n+m}) < ∞, and A = {x : θ^n(μ, x) ≥ 1}. If M = 0, then
    μ(A) = 0. If M > 0, put F = ω_n^{-1} M and ρ_0 = 5 F^{1/n}. For x ∈ A
    the functions f(t) = ω_n^{-1} μ(B̄_t(x)) and
    g(t) = ω_n^{-1} ‖δμ‖(B̄_t(x)) satisfy the hypotheses of
    [simon_18_7] with c = 5: hypothesis (1) is [simon_monotonicity]
    divided by ω_n, and hypothesis (2) follows from θ^n(μ, x) ≥ 1. Hence
    there is ρ_x with 0 < ρ_x < ρ_0 and
    μ(B̄_{5ρ_x}(x)) ≤ 2^{-1} 5^n ρ_0 ‖δμ‖(B̄_{ρ_x}(x)). The 5r covering
    theorem yields a countable set D ⊂ A such that the balls B̄_{ρ_x}(x),
    x ∈ D, are disjoint and A ⊂ ⋃_{x ∈ D} B̄_{5ρ_x}(x). Summing,

        μ(A) ≤ 2^{-1} 5^n ρ_0 ‖δμ‖(R^{n+m}) = γ M^{1/n} ‖δμ‖(R^{n+m}),

    with γ = 2^{-1} 5^{n+1} (ω_n^{-1})^{1/n}, which depends only on n.

    Divergences. Simon's 18.6 concerns θ ≥ 1 almost everywhere and
    integrands h ∈ C^1_c; as in Menne's modification, the covering is
    applied to the points of A only and h = 1. The constant is that of
    the modified calculus lemma (see SimonCalculusLemma.v). The γ_n of
    Menne (2010), 3.3, is [menne_3_3_gamma] of
    Menne2009IsoperimetricStatement.v; [menne_3_3_gamma_spec] gives its
    properties from 2.2, with positivity resting on Remark 2.4, which is
    a hypothesis ([menne2009_2_4_statement]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  cardinality reals constructive_ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls MetricDensities PositiveRadiusLimits ExtendedRealBounds PartialFunctionUP
  MeasureUP MeasureBasic MeasureIndexedCover MeasureCountableAdditivity NonnegativeSum
  NonnegativeSumScale BorelRegularMeasureUP TopologicalBorel RadonMeasureUP EuclideanBallVolume
  EuclideanMetricSeparability StructureEuclideanFiniteRadon ExtendedPositivePower RealPower
  LebesgueScalarMeasure MeasureSubsetIntegral SummableRealFunctionUP RealSubsetFiniteScale
  IndexedBallSelection.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardFirstVariationFunctional.
From Menne2010 Require Import DensityLowerBoundStatement Menne2009IsoperimetricStatement
  SimonCalculusLemma SimonMonotonicity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteMeasureValues.
Variable R : realType.

(** A measure with finite total value takes finite values. Supporting
    lemma. *)
Local Lemma finite_measure_valueE (T : choiceType) (nu : set T -> \bar R) (S : set T) :
  is_measure nu -> (nu setT < +oo)%E -> (fine (nu S))%:E = nu S.
Proof.
move=> hnu top; apply: fineK; rewrite ge0_fin_numE ?(measure_nonnegative hnu) //.
exact: le_lt_trans (measure_mono hnu (subsetT S)) top.
Qed.

(** The finite values of such a measure are monotone. Supporting
    lemma. *)
Local Lemma finite_measure_fine_mono (T : choiceType) (nu : set T -> \bar R)
    (S S' : set T) :
  is_measure nu -> (nu setT < +oo)%E -> S `<=` S' -> fine (nu S) <= fine (nu S').
Proof.
move=> hnu top sub; rewrite -lee_fin !finite_measure_valueE //.
exact: measure_mono hnu _ _ sub.
Qed.

(** The finite values of such a measure are nonnegative. Supporting
    lemma. *)
Local Lemma finite_measure_fine_ge0 (T : choiceType) (nu : set T -> \bar R) (S : set T) :
  is_measure nu -> (nu setT < +oo)%E -> 0 <= fine (nu S).
Proof.
by move=> hnu top; rewrite -lee_fin finite_measure_valueE ?(measure_nonnegative hnu).
Qed.

End FiniteMeasureValues.

Section Simon18_6.
Variables (R : realType) (N k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R N)).
Local Notation GB := (grassmann_bundle R N k).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation omega k := (euclidean_unit_ball_volume R k).

(** Source for [simon_18_6_radius]: Simon (1983), proof of 18.6,
    p. 94, with ‖δV‖ in place of |H| μ_V: if V is a k varifold in R^N
    with ‖V‖(R^N) = M > 0 and ‖δV‖(R^N) < ∞, and θ^k(‖V‖, x) ≥ 1, then
    for some ρ with 0 < ρ < ρ_0 = 5 (ω_k^{-1} M)^{1/k}
    ‖V‖ B̄_{5ρ}(x) ≤ 2^{-1} 5^k ρ_0 ‖δV‖ B̄_ρ(x). Supporting result. *)
Lemma simon_18_6_radius (V : set GB -> \bar R) (M : R) (x : X) (t : \bar R) :
  (0 < k)%N -> is_varifold V -> is_radon_measure (total_first_variation V) ->
  varifold_weight V setT = M%:E -> (total_first_variation V setT < +oo)%E -> 0 < M ->
  partial_function_graph (metric_density k (varifold_weight V)) x t -> (1 <= t)%E ->
  let rho0 := 5 * real_power (M / omega k) k%:R^-1 in
  exists2 rho, 0 < rho < rho0 &
    (varifold_weight V (Ball x (5 * rho)) <=
      (5 ^+ k * rho0 / 2)%:E * total_first_variation V (Ball x rho))%E.
Proof.
move=> k0 is_V radon_var muT var_fin M0 density t1 rho0.
set mu := varifold_weight V; set var := total_first_variation V.
have hmu : is_measure mu := (allard_3_1 is_V).1.
have hvar : is_measure var := total_first_variation_is_measure is_V.
have mu_fin : (mu setT < +oo)%E by rewrite /mu muT ltry.
have w0 : 0 < omega k := (euclidean_unit_ball_volumeE R k).2.
have ball_mono s s' : s <= s' -> Ball x s `<=` Ball x s'.
  by move=> ss' z /= xz; exact: le_trans xz ss'.
pose f s := fine (mu (Ball x s)) / omega k.
pose g s := fine (var (Ball x s)) / omega k.
pose F := M / omega k.
have F0 : 0 < F by rewrite divr_gt0.
have five_k : 13 < 3 * 5 ^+ k :> R.
  have : 5 <= 5 ^+ k :> R by rewrite -[X in X <= _]expr1 ler_eXn2l // ltr1n.
  lra.
have f_mono s s' : 0 < s -> s <= s' -> f s <= f s'.
  move=> _ ss'; apply: ler_wpM2r; first by rewrite invr_ge0 ltW.
  exact: finite_measure_fine_mono hmu mu_fin (ball_mono _ _ ss').
have g_mono s s' : 0 < s -> s <= s' -> g s <= g s'.
  move=> _ ss'; apply: ler_wpM2r; first by rewrite invr_ge0 ltW.
  exact: finite_measure_fine_mono hvar var_fin (ball_mono _ _ ss').
have f_le s : 0 < s -> f s <= F.
  move=> _; apply: ler_wpM2r; first by rewrite invr_ge0 ltW.
  have := finite_measure_fine_mono hmu mu_fin (subsetT (Ball x s)).
  by rewrite /mu muT.
have monotonicity sigma s : 0 < sigma -> sigma < s ->
    exists (h : R -> R) (I : R),
      [/\ forall u, sigma <= u -> u <= s -> h u <= g u / u ^+ k,
        is_measure_subset_integral (@lebesgue_scalar_measure R) `[sigma, s]
          (real_total_integrand h) I%:E &
        f sigma / sigma ^+ k <= f s / s ^+ k + I].
  move=> sigma0 sigma_s.
  have [h0 [Bm [h0_bound integral mono]]] := simon_monotonicity x is_V radon_var sigma0 sigma_s.
  exists (fun u => (omega k)^-1 * h0 u), ((omega k)^-1 * Bm); split.
  - move=> u sigma_u _.
    have u0 : 0 < u := lt_le_trans sigma0 sigma_u.
    have -> : g u / u ^+ k = (omega k)^-1 * (fine (var (Ball x u)) / u ^+ k).
      by rewrite /g; ring.
    by apply: ler_wpM2l; [rewrite invr_ge0 ltW | exact: h0_bound].
  - apply: (real_subset_integral_multiply_finite_scale
      (@lebesgue_scalar_is_measure R) _ _ integral).
      by rewrite invr_eq0 gt_eqF.
    by [].
  - have e s' : f s' / s' ^+ k = (omega k)^-1 * (fine (mu (Ball x s')) / s' ^+ k).
      by rewrite /f; ring.
    rewrite !e -mulrDr; apply: ler_wpM2l; first by rewrite invr_ge0 ltW.
    exact: mono.
have rho00 : 0 < rho0 by rewrite /rho0 mulr_gt0 ?real_power_strictly_positive.
have ratio theta : theta < 1 -> exists2 sigma, 0 < sigma < rho0 & theta < f sigma / sigma ^+ k.
  move=> theta1; apply: contrapT=> none.
  have small s : 0 < s < rho0 -> f s / s ^+ k <= theta.
    by move=> s_bounds; rewrite leNgt; apply/negP=> lt; apply: none; exists s.
  have dens s : 0 < s -> metric_ball_density k mu x s = (f s / s ^+ k)%:E.
    move=> s0; rewrite /metric_ball_density -[mu (Ball x s)]finite_measure_valueE //.
    rewrite inver gt_eqF ?metric_ball_density_denominator_positive // -EFinM /f.
    by rewrite invfM mulrA.
  have sup_le : (extended_real_sup (positive_radius_values (metric_ball_density k mu x) rho0)
      <= theta%:E)%E.
    apply: extended_real_sup_least=> y [s [s_bounds ->]].
    by rewrite dens ?lee_fin ?small //; case/andP: s_bounds.
  have upper := positive_radius_upper_le_level (metric_ball_density k mu x) rho00.
  have [upperE _] := (metric_density_graph _ _ _ _).1 density.
  move: upper; rewrite -/(upper_metric_density k mu x) upperE=> upper.
  have : (1%:E <= theta%:E)%E := le_trans t1 (le_trans upper sup_le).
  by rewrite lee_fin; lra.
have [rho rho_bounds le] :=
  simon_18_7 k0 (ltr0n _ 5) five_k F0 f_mono g_mono f_le monotonicity ratio.
exists rho=> //.
rewrite -[mu _]finite_measure_valueE // -[var _]finite_measure_valueE // -EFinM lee_fin.
move: le; rewrite /f /g.
have wi0 : 0 < (omega k)^-1 by rewrite invr_gt0.
set a := fine _; set b := fine _.
have -> : 5 ^+ k * rho0 * (b / omega k) / 2 = 5 ^+ k * rho0 / 2 * b / omega k.
  by ring.
by rewrite ler_pM2r.
Qed.

End Simon18_6.

Section Menne2009Isoperimetric.
Variable R : realType.
Local Notation omega n := (euclidean_unit_ball_volume R n).

(** Source for [menne2009_2_2_constant]: Menne (2009), Theorem 2.2,
    p. 255, with the explicit constant γ = 2^{-1} 5^{n+1} (ω_n^{-1})^{1/n},
    proved by the modification of Simon (1983), 18.6–18.7, described in
    the header, with the 5r covering theorem of Federer 2.8.4–2.8.6 in
    place of the Besicovitch covering theorem. Direct formalisation. *)
Theorem menne2009_2_2_constant (n m : nat) : (0 < n)%N ->
  menne_3_3_isoperimetric_property n m (5 ^+ n.+1 * real_power (omega n)^-1 n%:R^-1 / 2).
Proof.
move=> n0 V mu variation is_rect mu_fin var_fin.
have w0 : 0 < omega n := (euclidean_unit_ball_volumeE R n).2.
set gamma := 5 ^+ n.+1 * real_power (omega n)^-1 n%:R^-1 / 2.
have root0 : 0 < real_power (omega n)^-1 n%:R^-1.
  by rewrite real_power_strictly_positive // invr_gt0.
have gamma0 : 0 < gamma by rewrite /gamma divr_gt0 // mulr_gt0 // exprn_gt0.
have is_V := is_rect.1.
have hmu : is_measure mu := (allard_3_1 is_V).1.
have hvar : is_measure variation := total_first_variation_is_measure is_V.
have borel_var := total_first_variation_borel_regular is_V.
have radon_var : is_radon_measure variation :=
  structure_euclidean_finite_borel_radon hvar borel_var var_fin.
set A := [set x | _].
set M := fine (mu setT); set D := fine (variation setT).
have muT : mu setT = M%:E by rewrite finite_measure_valueE.
have varT : variation setT = D%:E by rewrite finite_measure_valueE.
have M0 : 0 <= M := finite_measure_fine_ge0 setT hmu mu_fin.
have D0 : 0 <= D := finite_measure_fine_ge0 setT hvar var_fin.
have powE : extended_positive_power (mu setT) n%:R^-1 = (real_power M n%:R^-1)%:E.
  by rewrite muT.
rewrite powE varT -!EFinM.
have [M_le0 | M_pos] := leP M 0.
  apply: le_trans (measure_mono hmu (subsetT A)) _; rewrite muT lee_fin.
  apply: le_trans M_le0 _; apply: mulr_ge0=> //.
  by apply: mulr_ge0; [exact: ltW | exact: real_power_nonnegative].
pose rho0 := 5 * real_power (M / omega n) n%:R^-1.
pose K := 5 ^+ n * rho0 / 2.
have rho00 : 0 < rho0 by rewrite /rho0 mulr_gt0 ?real_power_strictly_positive ?divr_gt0.
have K0 : 0 <= K by rewrite /K divr_ge0 // mulr_ge0 ?exprn_ge0 // ltW.
have radius x : exists r, A x ->
    0 < r < rho0 /\ (mu (metric_closed_ball x (5 * r)) <=
      K%:E * variation (metric_closed_ball x r))%E.
  case: (pselect (A x))=> [[t density t1] | notA]; last by exists 1.
  have [r r_bounds le] := simon_18_6_radius n0 is_V radon_var muT var_fin M_pos density t1.
  by exists r.
have [r hr] := choice radius.
have r_pos x : A x -> 0 < r x by move=> Ax; case/andP: (hr x Ax).1.
have r_bound : exists M', forall x, A x -> r x <= M'.
  by exists rho0=> x Ax; case/andP: (hr x Ax).1=> _ /ltW.
have [Dset [DA [Dcount [Ddisj [_ Dcover]]]]] :=
  @indexed_bounded_radius_disjoint_fivefold_cover R _ _ A id r
    (euclidean_metric_separable R (n + m)) r_pos r_bound.
have cover : A `<=` \bigcup_(x in Dset) metric_closed_ball x (5 * r x).
  by move=> z Az; apply: Dcover; exists z.
have step1 := @measure_indexed_cover R _ _ mu hmu A Dset
  (fun x => metric_closed_ball x (5 * r x)) Dcount cover.
have step2 : (nonnegative_sum Dset (fun x => mu (metric_closed_ball x (5 * r x))) <=
    nonnegative_sum Dset (fun x => K%:E * variation (metric_closed_ball x (r x))))%E.
  by apply: nonnegative_sum_mono=> x Dx; exact: (hr x (DA x Dx)).2.
have step3 := @nonnegative_sum_scale R _ Dset
  (fun x => variation (metric_closed_ball x (r x))) K K0
  (fun x _ => measure_nonnegative hvar _).
have meas x : Dset x -> measure_measurable variation (metric_closed_ball x (r x)).
  move=> _; apply: (borel_regular_borel_measurable hvar borel_var).
  exact/closed_borel_set/metric_closed_ball_closed.
have disjoint x y : Dset x -> Dset y -> x != y -> forall z,
    metric_closed_ball x (r x) z -> metric_closed_ball y (r y) z -> False.
  move=> Dx Dy xy z zx zy.
  have xy' : x <> y by move=> exy; move: xy; rewrite exy eqxx.
  have both : (metric_closed_ball (id x) (r x) `&` metric_closed_ball (id y) (r y)) z by [].
  by rewrite (Ddisj x y Dx Dy xy') in both.
have step4 := @measure_countable_disjoint_additivity R _ _ variation hvar Dset
  (fun x => metric_closed_ball x (r x)) Dcount meas disjoint.
have Kgamma : K = gamma * real_power M n%:R^-1.
  rewrite /K /rho0 /gamma real_power_product ?invr_ge0 ?(ltW w0) // exprS; ring.
rewrite -Kgamma EFinM -varT.
apply: le_trans step1 _; apply: le_trans step2 _; rewrite step3 -step4.
by apply: lee_wpmul2l; [rewrite lee_fin | exact: measure_mono hvar _ _ (subsetT _)].
Qed.

(** Source for [menne2009_2_2]: Menne (2009), Theorem 2.2, p. 255,
    from [menne2009_2_2_constant]. Direct formalisation. *)
Theorem menne2009_2_2 : menne2009_2_2_statement R.
Proof.
move=> n n0; exists (5 ^+ n.+1 * real_power (omega n)^-1 n%:R^-1 / 2); split.
  apply: divr_gt0=> //; apply: mulr_gt0; first exact: exprn_gt0.
  by rewrite real_power_strictly_positive // invr_gt0 (euclidean_unit_ball_volumeE R n).2.
by move=> m; exact: menne2009_2_2_constant.
Qed.

(** Source for [menne_3_3_gamma_spec]: Menne (2010), Definition 3.3,
    p. 380, with Menne (2009), Theorem 2.2 ([menne2009_2_2]) and Remark
    2.4: the number γ_n is finite and positive, it has the property of
    3.3 in every codimension, and it is the least such number. Remark
    2.4 ([menne2009_2_4_statement]) remains a hypothesis; without it the
    set of admissible constants is not known to be bounded below. Direct
    formalisation, conditional on 2.4. *)
Theorem menne_3_3_gamma_spec : menne2009_2_4_statement R ->
  forall n : nat, (0 < n)%N ->
  [/\ 0 < menne_3_3_gamma R n,
    forall m : nat, menne_3_3_isoperimetric_property n m (menne_3_3_gamma R n) &
    forall gamma : R, (forall m : nat, menne_3_3_isoperimetric_property n m gamma) ->
      menne_3_3_gamma R n <= gamma].
Proof. exact: menne_3_3_gamma_of_statements menne2009_2_2. Qed.

End Menne2009Isoperimetric.
