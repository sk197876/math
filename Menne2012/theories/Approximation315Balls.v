(** Menne (2010), proof of Lemma 3.15, pp. 391–395: Lemma 3.4 and
    Menne (2009), 2.5, applied on open balls B_ρ(x) contained in the open
    domain U of an integral varifold, and the consequences for the points
    of A = C(T, a, r, h) ∖ B.

    The statements 3.4 and 2.5 concern a varifold in the open ball B_r(a).
    For a varifold V in U and B_ρ(x) ⊆ U they are applied to V⌞G_n(B_ρ(x))
    ([allard_local_open_restrict]), which has the same weight, first
    variation and tilt measure on the subsets of B_ρ(x) and Θ^n ≥ 1 almost
    everywhere by the local form of Allard 3.5(1)(c)
    ([allard_local_density_at_least_one]) ([menne_3_4_open],
    [menne2009_2_5_open]).

    The smallness conditions of B and H refer to closed balls B̄_ρ(x),
    0 < ρ < 2r, and to the open ball B_{2r}(x) respectively. An estimate
    ν(B̄_t(x)) ≤ F(μ(B̄_t(x))) for 0 < t < ρ passes to the open ball B_ρ(x)
    when the open sets are ν measurable and F is nondecreasing, by Federer
    2.1.3(4) ([menne_open_ball_closed_bound]); open sets are measurable for
    ‖δμ‖ and for the tilt measure ([menne_local_variation_open_measurable],
    [menne_local_tilt_open_measurable]).

    For x ∈ A with θ^{*n}(μ, x) > 0 all balls B̄_ρ(x), 0 < ρ < 2r, are good
    for ε_1 ([menne_3_15_A_good_balls]). If x ∈ spt μ, Lemma 3.4 yields
    μ(B_ρ(x)) ≥ (1 − δ) ω_n ρ^n for 0 < ρ ≤ 2r, in particular
    θ_*^n(μ, x) ≥ 1 − δ; with 1 − δ = δ_3/2 this is the first basic property
    of A in Menne's proof of (1) and (2) ([menne_3_15_A_density]). Menne
    (2009), 2.5, yields x ∈ H, the inclusion A ∩ spt μ ⊆ H of (4) in its
    corrected form ([menne_3_15_A_in_H]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology.
From mathcomp Require Import lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HomInner MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic
  MeasurePushforward PushforwardMeasurableSets MeasureDensity MeasureAlmostUP MeasureAlmostBasic
  MeasureSupport MeasureContinuityBelow ExtendedRealOrderLimit ExtendedRealLimitBounds
  ExtendedRealBounds RadonMeasureUP MetricDensities PositiveRadiusLimits PartialFunctionUP
  SummableRealFunctionUP PartialExtendedOrderLoci ExtendedPositivePower RealPower
  EuclideanBallVolume.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement AllardLocalVarifoldOpenRestriction
  AllardSuperlevelVariationOpen AllardLocalIntegralDensity.
From Menne2010 Require Import MultilayerStatements DensityLowerBoundStatement Menne2009Statements
  ApproximationStatement ApproximationPreliminaries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenBallBounds.
Variables (R : realType) (X : metricType R).

(** Source for [menne_open_ball_exhaustion]: B_ρ(x) is the union of the
    increasing open balls B_{ρ(1 − 1/(k+2))}(x), k ∈ N. Supporting lemma. *)
Lemma menne_open_ball_exhaustion (x : X) (rho : R) :
  0 < rho ->
  metric_open_ball x rho = \bigcup_k metric_open_ball x (rho * (1 - (k.+2)%:R^-1)).
Proof.
move=> rho0; apply/seteqP; split=> y; last first.
  move=> [k _]; rewrite /metric_open_ball /= => hy; apply: lt_le_trans hy _.
  by rewrite -[leRHS]mulr1 ler_pM2l // gerBl invr_ge0.
rewrite /metric_open_ball /= => hy.
set d := mdist x y in hy *.
have gap : 0 < rho - d by rewrite subr_gt0.
pose k := Num.bound (rho / (rho - d)).
have hk : rho / (rho - d) < (k.+2)%:R.
  apply: lt_le_trans (archi_boundP _) _; first by rewrite divr_ge0 ?ltW.
  by rewrite ler_nat -addn2 leq_addr.
exists k=> //=; rewrite ltr_pdivrMr // in hk.
have c0 : 0 < (k.+2)%:R :> R by rewrite ltr0n.
rewrite mulrBr mulr1 ltrBrDr -ltrBrDl.
by rewrite ltr_pdivrMr // mulrC.
Qed.

(** Source for [menne_open_ball_closed_bound]: Federer 2.1.3(4), p. 55:
    if ν(B̄_t(x)) ≤ F(μ(B̄_t(x))) for 0 < t < ρ, the open balls are
    ν measurable and F is nondecreasing on [0, ∞], then
    ν(B_ρ(x)) ≤ F(μ(B_ρ(x))). Supporting lemma. *)
Lemma menne_open_ball_closed_bound (nu mu : set X -> \bar R) (F : \bar R -> \bar R)
    (x : X) (rho : R) :
  is_measure nu -> is_measure mu -> 0 < rho ->
  (forall t, measure_measurable nu (metric_open_ball x t)) ->
  (forall a b, (0 <= a)%E -> (a <= b)%E -> (F a <= F b)%E) ->
  (forall t, 0 < t < rho -> (nu (metric_closed_ball x t) <= F (mu (metric_closed_ball x t)))%E) ->
  (nu (metric_open_ball x rho) <= F (mu (metric_open_ball x rho)))%E.
Proof.
move=> measure_nu measure_mu rho0 measurable_balls F_mono closed_bound.
pose t k : R := rho * (1 - (k.+2)%:R^-1).
have t_pos k : 0 < t k.
  rewrite mulr_gt0 // subr_gt0 invf_lt1 ?ltr0n //.
  by rewrite ltr1n.
have t_lt k : t k < rho by rewrite -[ltRHS]mulr1 ltr_pM2l // gtrBl invr_gt0 ltr0n.
have t_mono i j : (i <= j)%N -> metric_open_ball x (t i) `<=` metric_open_ball x (t j).
  move=> ij y; rewrite /metric_open_ball /= => hy; apply: lt_le_trans hy _.
  rewrite ler_pM2l // lerD2l lerN2 lef_pV2 ?posrE ?ltr0n //.
  by rewrite ler_nat.
have [_ limit] := measure_continuity_below measure_nu (fun k => measurable_balls (t k)) t_mono.
rewrite [in nu _](menne_open_ball_exhaustion x rho0).
apply: (extended_order_limit_upper_bound limit)=> k.
have sub_k : metric_open_ball x (t k) `<=` metric_closed_ball x (t k).
  by move=> y; exact: ltW.
apply: le_trans (measure_mono measure_nu sub_k) _.
have t_range : 0 < t k < rho by rewrite t_pos t_lt.
apply: le_trans (closed_bound _ t_range) _.
apply: F_mono; first exact: measure_nonnegative.
apply: (measure_mono measure_mu)=> y.
rewrite /metric_closed_ball /metric_open_ball /= => hy; exact: le_lt_trans hy (t_lt k).
Qed.

End OpenBallBounds.

Section PowerMonotone.
Variable R : realType.

(** Source for [menne_power_monotone]: the map t ↦ t^p on [0, ∞] is
    nondecreasing for p ≥ 0; for p = 0 it is constant 1 on [0, ∞[ with the
    convention 0^0 = 1. Supporting lemma. *)
Lemma menne_power_monotone (p : R) (a b : \bar R) :
  0 <= p -> (0 <= a)%E -> (a <= b)%E ->
  (extended_positive_power a p <= extended_positive_power b p)%E.
Proof.
move=> p0 a0 ab; have [->|p_pos] := eqVneq p 0; last first.
  by apply: extended_positive_power_monotone=> //; rewrite lt_neqAle eq_sym p_pos.
case: a a0 ab=> [a| |] //=; case: b=> [b| |] //= _ _.
  by rewrite !real_power_zero_exponent.
by rewrite leey.
Qed.

(** Source for [menne_exponent_nonneg]: 1 − 1/n ≥ 0, with 1/0 = 0.
    Supporting lemma. *)
Lemma menne_exponent_nonneg (n : nat) : 0 <= 1 - n%:R^-1 :> R.
Proof.
case: n=> [|k]; first by rewrite invr0 subr0.
by rewrite subr_ge0 invf_le1 ?ltr0n // ler1n.
Qed.

End PowerMonotone.

Section LocalVarifoldBalls.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R (n + m) n).
Local Notation pi := (@grassmann_bundle_point R (n + m) n).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation OBall := (@metric_open_ball R X).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation pow t := (extended_positive_power t (1 - n%:R^-1)).

Variables (U : set X) (V : set (L U) -> \bar R).
Hypothesis integral_V : is_local_integral_varifold V.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (n + m) n U V).
Local Notation tilt T := (menne_local_tilt T V).

(** Source for [menne_local_variation_open_measurable]: Allard 4.2,
    p. 435: open sets are ‖δμ‖ measurable. Supporting lemma. *)
Lemma menne_local_variation_open_measurable (W : set X) :
  open W -> measure_measurable variation W.
Proof. exact: slice_local_variation_measurable integral_V.1. Qed.

(** Source for [menne_local_tilt_is_measure]: Federer 2.4.10, p. 85, and
    2.1.2, p. 54: the tilt measure A ↦ ∫_A |T_ξ μ − T| dμ(ξ) is a measure,
    and open sets are measurable for it. Supporting lemma. *)
Lemma menne_local_tilt_is_measure (T : G) :
  is_measure (tilt T) /\ forall W : set X, open W -> measure_measurable (tilt T) W.
Proof.
have [measure_V radon_V] := integral_V.1.
pose M := allard_local_to_ambient V.
have measure_M : is_measure M := measure_pushforward_is_measure _ measure_V.
have nonnegative : measure_almost_everywhere M
    (partial_extended_nonnegative_locus (real_total_integrand (menne_tilt_weight T))).
  rewrite /measure_almost_everywhere.
  have -> : ~` partial_extended_nonnegative_locus (real_total_integrand (menne_tilt_weight T)) =
      set0.
    apply/seteqP; split=> // z; apply; exists (menne_tilt_weight T z)%:E; split.
      exact/real_total_integrand_graph.
    by rewrite lee_fin; exact: inner_norm_nonnegative.
  exact: measure_empty measure_M.
split.
  by apply: measure_pushforward_is_measure; exact: measure_with_density_is_measure.
move=> W open_W; apply: pushforward_measurable_from_preimage.
apply: measure_with_density_measurable=> //.
apply: pushforward_measurable_from_preimage.
apply: (radon_open_measurable radon_V).
apply: (continuousP _).1; first exact: (@metric_subset_inclusion_continuous R GB (pi @^-1` U)).
apply: (continuousP _).1 W open_W.
exact: (@grassmann_bundle_point_continuous R (n + m) n).
Qed.

(** Source for [menne_good_ball_open]: Federer 2.1.3(4), p. 55: if the
    two smallness conditions hold on B̄_t(x) for 0 < t < ρ, they hold on
    B_ρ(x). Supporting lemma. *)
Lemma menne_good_ball_open (T : G) (epsilon : R) (x : X) (rho : R) :
  0 <= epsilon -> 0 < rho ->
  (forall t, 0 < t < rho -> menne_good_ball mu variation (tilt T) epsilon x t) ->
  (variation (OBall x rho) <= epsilon%:E * pow (mu (OBall x rho)))%E /\
  (tilt T (OBall x rho) <= epsilon%:E * mu (OBall x rho))%E.
Proof.
move=> epsilon0 rho0 good.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have measure_variation := allard_local_total_first_variation_is_measure integral_V.1.
have [measure_tilt measurable_tilt] := menne_local_tilt_is_measure T.
split.
  apply: (menne_open_ball_closed_bound (F := fun a => epsilon%:E * pow a)%E)=> //.
  - by move=> t; apply: menne_local_variation_open_measurable; exact: metric_open_ball_open.
  - move=> a b a0 ab; apply: lee_wpmul2l; first by rewrite lee_fin.
    by apply: menne_power_monotone=> //; exact: menne_exponent_nonneg.
  - by move=> t ht; exact: (good t ht).1.
apply: (menne_open_ball_closed_bound (F := fun a => epsilon%:E * a)%E)=> //.
- by move=> t; apply: measurable_tilt; exact: metric_open_ball_open.
- by move=> a b _ ab; apply: lee_wpmul2l=> //; rewrite lee_fin.
- by move=> t ht; exact: (good t ht).2.
Qed.

Section BallRestriction.
Variables (x : X) (rho : R).
Hypothesis ball_U : OBall x rho `<=` U.
Local Notation W := (OBall x rho).
Let open_W : open W := metric_open_ball_open x rho.
Local Notation V' := (@allard_local_open_restrict R (n + m) n U W V).

(** Source for [menne_ball_restrict]: Allard 3.1, 3.5 and 4.2; Menne
    (2010), p. 370: V⌞G_n(B_ρ(x)) is an integral varifold in B_ρ(x) with
    the same weight, first variation, tilt measures and support on the
    subsets of B_ρ(x); it is rectifiable, has locally bounded first
    variation if V has, and has Θ^n ≥ 1 almost everywhere. Supporting
    lemma. *)
Lemma menne_ball_restrict :
  [/\ is_local_integral_varifold V', is_local_rectifiable_varifold V',
    menne_locally_bounded_variation V -> menne_locally_bounded_variation V',
    measure_almost_everywhere_on (local_varifold_weight V') W
      [set y | exists2 t, partial_function_graph (metric_density n (local_varifold_weight V')) y t
        & (1 <= t)%E] &
    [/\ forall S, S `<=` W -> local_varifold_weight V' S = mu S,
      forall S, S `<=` W ->
        @allard_local_total_first_variation R (n + m) n W V' S = variation S,
      forall T S, S `<=` W -> menne_local_tilt T V' S = tilt T S &
      forall y, W y -> measure_support (local_varifold_weight V') y <-> measure_support mu y]].
Proof.
have integral' := allard_local_open_restrict_integral ball_U open_W integral_V.
split=> //.
- exact: local_integral_varifold_rectifiable.
- by move=> bounded; exact: (menne_open_restrict_bounded_variation ball_U open_W integral_V.1 bounded).
- exact: allard_local_density_at_least_one open_W integral'.
split.
- by move=> S sub_S; exact: allard_local_open_restrict_weight_agree.
- by move=> S sub_S; exact: (allard_local_open_restrict_variation ball_U open_W integral_V.1 sub_S).
- by move=> T S sub_S; exact: (menne_open_restrict_tilt open_W T integral_V.1 sub_S).
- by move=> y hy; exact: (menne_open_restrict_support open_W integral_V.1 hy).
Qed.

End BallRestriction.

End LocalVarifoldBalls.

Section OpenForms.
Variable R : realType.
Local Notation E n m := (R_n R (n + m)).
Local Notation X n m := (inner_metric_space (@euclidean_inner_productP R (n + m))).
Local Notation L n m W :=
  (@metric_subset R (grassmann_bundle R (n + m) n)
    (@grassmann_bundle_point R (n + m) n @^-1` W)).
Local Notation omega n := (euclidean_unit_ball_volume R n).
Local Notation Ball := (@metric_closed_ball R _).
Local Notation OBall := (@metric_open_ball R _).

(** Source for [menne_3_4_open_property]: Menne (2010), Lemma 3.4,
    p. 380: the conclusion of 3.4 for the number ε, for varifolds V in an
    open set U and open balls B_ρ(x) ⊆ U. Definition. *)
Definition menne_3_4_open_property (m n : nat) (gamma delta epsilon : R) : Prop :=
  forall (U : set (X n m)) (V : set (L n m U) -> \bar R) (x : X n m) (rho : R),
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R (n + m) n U V in
    open U -> is_local_integral_varifold V -> menne_locally_bounded_variation V ->
    0 < rho -> OBall x rho `<=` U -> measure_support mu x ->
    (forall t, 0 < t < rho ->
      (variation (Ball x t) <=
        ((2 * gamma)^-1)%:E * extended_positive_power (mu (Ball x t)) (1 - n%:R^-1))%E) ->
    (variation (OBall x rho) <=
      epsilon%:E * extended_positive_power (mu (OBall x rho)) (1 - n%:R^-1))%E ->
    (((1 - delta) * omega n * rho ^+ n)%:E <= mu (OBall x rho))%E.

(** Source for [menne_3_4_open]: Menne (2010), Lemma 3.4, p. 380, for a
    varifold V in an open set U and an open ball B_ρ(x) ⊆ U: applied to
    V⌞G_n(B_ρ(x)). Consequence of [menne_3_4_statement]. *)
Theorem menne_3_4_open : menne_3_4_statement R ->
  forall (m n : nat) (gamma delta : R),
    (0 < n)%N -> 0 < gamma -> menne_3_3_isoperimetric_property n m gamma -> 0 < delta ->
  exists2 epsilon : R, 0 < epsilon & menne_3_4_open_property m n gamma delta epsilon.
Proof.
move=> h34 m n gamma delta n0 gamma0 iso delta0.
have [epsilon [epsilon0 property]] := h34 m n gamma delta n0 gamma0 iso delta0.
exists epsilon=> // U V x rho mu variation open_U integral_V bounded_V rho0 ball_U
  support_x small_closed small_open.
rewrite /mu /variation in support_x small_closed small_open *.
have [_ rectifiable' bounded' density' [weight' variation' _ support']] :=
  menne_ball_restrict integral_V ball_U.
have ball_closed t : 0 < t < rho -> Ball x t `<=` OBall x rho.
  by move=> /andP [_ t_rho] y; rewrite /metric_closed_ball /metric_open_ball /=;
    move=> hy; exact: le_lt_trans hy t_rho.
rewrite -weight' //; apply: (property x rho)=> //.
- exact: bounded' bounded_V.
- by apply/support'=> //; rewrite /metric_open_ball /= mdistxx.
- move=> t ht; rewrite variation' ?weight' //; [exact: small_closed | exact: ball_closed..].
- by rewrite variation' ?weight'.
Qed.

(** Source for [menne2009_2_5_open]: Menne (2009), 2.5, p. 256, with
    p = 1, for a varifold V in an open set U and an open ball B_ρ(x) ⊆ U:
    applied to V⌞G_n(B_ρ(x)). Consequence of [menne2009_2_5_statement]. *)
Theorem menne2009_2_5_open : menne2009_2_5_statement R ->
  forall (m n : nat) (gamma epsilon : R),
    (0 < n)%N -> 0 < gamma -> menne_3_3_isoperimetric_property n m gamma ->
    0 < epsilon < gamma^-1 ->
  forall (U : set (X n m)) (V : set (L n m U) -> \bar R) (x : X n m) (rho : R),
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R (n + m) n U V in
    open U -> is_local_integral_varifold V -> menne_locally_bounded_variation V ->
    0 < rho -> OBall x rho `<=` U -> measure_support mu x ->
    (forall t, 0 < t < rho ->
      (variation (Ball x t) <=
        epsilon%:E * extended_positive_power (mu (Ball x t)) (1 - n%:R^-1))%E) ->
    forall t, 0 < t < rho ->
      ((((gamma^-1 - epsilon) / n%:R) ^+ n * t ^+ n)%:E <= mu (Ball x t))%E.
Proof.
move=> h25 m n gamma epsilon n0 gamma0 iso epsilon_bounds U V x rho mu variation open_U
  integral_V bounded_V rho0 ball_U support_x small_closed.
rewrite /mu /variation in support_x small_closed *.
have [_ rectifiable' bounded' density' [weight' variation' _ support']] :=
  menne_ball_restrict integral_V ball_U.
have ball_closed t : 0 < t < rho -> Ball x t `<=` OBall x rho.
  by move=> /andP [_ t_rho] y; rewrite /metric_closed_ball /metric_open_ball /=;
    move=> hy; exact: le_lt_trans hy t_rho.
move=> t ht; rewrite -weight'; last exact: ball_closed.
apply: (h25 m n gamma epsilon n0 gamma0 iso epsilon_bounds x rho)=> //.
- exact: bounded' bounded_V.
- by apply/support'=> //; rewrite /metric_open_ball /= mdistxx.
- move=> s hs; rewrite variation' ?weight' //; [exact: small_closed | exact: ball_closed..].
Qed.

End OpenForms.

Section ApproximationAPoints.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R (n + m) n).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation L W := (@metric_subset R GB (@grassmann_bundle_point R (n + m) n @^-1` W)).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation OBall := (@metric_open_ball R X).
Local Notation omega := (euclidean_unit_ball_volume R n).
Local Notation pow t := (extended_positive_power t (1 - n%:R^-1)).

Variables (C : set X) (r : R) (T : G).
Local Notation U := (menne_ball_union C (2 * r)).
Variables (V : set (L U) -> \bar R) (epsilon1 : R).
Hypothesis integral_V : is_local_integral_varifold V.
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (n + m) n U V).
Local Notation tilt := (menne_local_tilt T V).
Local Notation B := (menne_3_15_bad_set mu variation tilt C r epsilon1).

(** Source for [menne_ball_union_is_open]: the set ⋃_{x ∈ X} B_s(x) is
    open. Supporting lemma. *)
Lemma menne_ball_union_is_open (Xs : set X) (s : R) : open (menne_ball_union Xs s).
Proof. by apply: bigcup_open=> x _; exact: metric_open_ball_open. Qed.

(** Source for [menne_3_15_center_ball]: Menne (2010), Lemma 3.15,
    p. 389: U = {x : dist(x, C(T, a, r, h)) < 2r} contains B_{2r}(x) for
    x ∈ C(T, a, r, h). Supporting lemma. *)
Lemma menne_3_15_center_ball (x : X) : C x -> OBall x (2 * r) `<=` U.
Proof. by move=> Cx y hy; exists x. Qed.

(** Source for [menne_3_15_A_good_balls]: Menne (2010), Lemma 3.15,
    p. 390, definition of B: if x ∈ C(T, a, r, h) ∖ B and
    θ^{*n}(μ, x) > 0, then the two smallness conditions with ε_1 hold on
    B̄_ρ(x) for 0 < ρ < 2r. Supporting lemma. *)
Lemma menne_3_15_A_good_balls (x : X) :
  C x -> ~ B x -> (0 < upper_metric_density n mu x)%E ->
  forall t, 0 < t < 2 * r -> menne_good_ball mu variation tilt epsilon1 x t.
Proof.
move=> Cx notB upper_x t ht; split; rewrite leNgt; apply/negP=> bad; apply: notB.
  by split=> //; split=> //; left; exists t.
by split=> //; split=> //; right; exists t.
Qed.

(** Source for [menne_ball_density_lower]: Federer 2.10.19, p. 181: a
    lower bound μ(B̄_t(x)) ≥ c α(n) t^n gives c ≤ μ(B̄_t(x))/(α(n) t^n).
    Supporting lemma. *)
Lemma menne_ball_density_lower (x : X) (t c : R) :
  0 < t -> ((c * omega * t ^+ n)%:E <= mu (Ball x t))%E ->
  (c%:E <= metric_ball_density n mu x t)%E.
Proof.
move=> t0 lower.
have d0 : 0 < omega * t ^+ n := metric_ball_density_denominator_positive n t0.
rewrite /metric_ball_density inver (gt_eqF d0).
have -> : c%:E = ((c * omega * t ^+ n) / (omega * t ^+ n))%:E.
  by rewrite -(mulrA c) mulfK ?gt_eqF.
by rewrite EFinM; apply: lee_wpmul2r=> //; rewrite lee_fin invr_ge0 ltW.
Qed.

Hypothesis bounded_V : menne_locally_bounded_variation V.

(** Source for [menne_3_15_A_density]: Menne (2010), proof of Lemma 3.15,
    p. 391: “For x ∈ A ∩ spt μ, θ_*^n(μ, x) ≥ δ_3/2 … implied by
    Lemma 3.4”, applied with δ = 1 − δ_3/2, here for an arbitrary δ and
    for the points with θ^{*n}(μ, x) > 0 (see the correction in
    ApproximationStatement.v). Lemma 3.4 applies on every ball B_ρ(x),
    0 < ρ ≤ 2r, as ε_1 ≤ (2γ)^{-1} and ε_1 ≤ ε_{3.4}. Proof step. *)
Lemma menne_3_15_A_density (gamma delta epsilon34 : R) (x : X) :
  0 < r -> menne_3_4_open_property m n gamma delta epsilon34 ->
  0 < epsilon1 -> epsilon1 <= epsilon34 -> epsilon1 <= (2 * gamma)^-1 ->
  C x -> ~ B x -> (0 < upper_metric_density n mu x)%E -> measure_support mu x ->
  (forall rho, 0 < rho <= 2 * r -> (((1 - delta) * omega * rho ^+ n)%:E <= mu (OBall x rho))%E) /\
  ((1 - delta)%:E <= lower_metric_density n mu x)%E.
Proof.
move=> r0 property34 epsilon1_pos epsilon1_le34 epsilon1_le_gamma Cx notB upper_x support_x.
have good := menne_3_15_A_good_balls Cx notB upper_x.
have pow0 (s : \bar R) : (0 <= pow s)%E := extended_positive_power_nonnegative _ _.
have open_bound rho : 0 < rho <= 2 * r ->
    (((1 - delta) * omega * rho ^+ n)%:E <= mu (OBall x rho))%E.
  move=> /andP [rho0 rho_le].
  have good_rho t : 0 < t < rho -> menne_good_ball mu variation tilt epsilon1 x t.
    by move=> /andP [t0 t_rho]; apply: good; rewrite t0 (lt_le_trans t_rho rho_le).
  have [small_open _] := menne_good_ball_open integral_V (ltW epsilon1_pos) rho0 good_rho.
  have := property34 U V x rho; rewrite /==> -> //.
  - exact: menne_ball_union_is_open.
  - move=> y hy; apply: (menne_3_15_center_ball Cx).
    by rewrite /metric_open_ball /=; exact: lt_le_trans hy rho_le.
  - move=> t ht; apply: le_trans (good_rho t ht).1 _.
    by apply: lee_wpmul2r=> //; rewrite lee_fin.
  - apply: le_trans small_open _.
    by apply: lee_wpmul2r=> //; rewrite lee_fin.
have r2 : 0 < 2 * r by rewrite mulr_gt0.
split=> //.
apply: le_trans (positive_radius_lower_ge_level _ r2).
apply: extended_real_inf_greatest=> _ [t [/andP [t0 t_r] ->]].
apply: menne_ball_density_lower=> //.
apply: le_trans (open_bound t _) _; first by rewrite t0 ltW.
by apply: (measure_mono (local_varifold_weight_is_measure integral_V.1))=> y; exact: ltW.
Qed.

(** Source for [menne_3_15_A_in_H]: Menne (2010), proof of Lemma 3.15(4),
    p. 395: “Since ε_1 ≤ ε ≤ (2γ_n)^{-1} and δ_5 ω_n ≤ (2γ_n n)^{-n}, the
    inclusion A ∩ spt μ ⊆ H follows from [11, 2.5]”, here for the points
    with θ^{*n}(μ, x) > 0 (see the correction in ApproximationStatement.v).
    The smallness conditions on B_{2r}(x) follow from those on B̄_ρ(x),
    0 < ρ < 2r, by [menne_good_ball_open]; Menne (2009), 2.5, gives
    μ(B̄_ρ(x)) ≥ ((γ^{-1} − ε_1)/n)^n ρ^n ≥ (2γn)^{-n} ρ^n ≥ δ_5 ω_n ρ^n.
    Proof step. *)
Lemma menne_3_15_A_in_H (gamma epsilon delta5 : R) (x : X) :
  menne2009_2_5_statement R -> (0 < n)%N -> 0 < r -> 0 < gamma ->
  menne_3_3_isoperimetric_property n m gamma ->
  0 < epsilon1 -> epsilon1 <= epsilon -> epsilon1 <= (2 * gamma)^-1 ->
  delta5 <= ((2 * gamma * n%:R)^-1) ^+ n / omega ->
  C x -> ~ B x -> (0 < upper_metric_density n mu x)%E -> measure_support mu x ->
  menne_3_15_H mu variation tilt C r epsilon delta5 x.
Proof.
move=> h25 n0 r0 gamma0 iso e1_pos e1_le e1_gamma delta5_le Cx notB upper_x support_x.
have good := menne_3_15_A_good_balls Cx notB upper_x.
have r2 : 0 < 2 * r by rewrite mulr_gt0.
have [small_var small_tilt] := menne_good_ball_open integral_V (ltW e1_pos) r2 good.
have pow0 (s : \bar R) : (0 <= pow s)%E := extended_positive_power_nonnegative _ _.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
split=> //; split.
  by apply: le_trans small_var _; apply: lee_wpmul2r=> //; rewrite lee_fin.
split.
  apply: le_trans small_tilt _; apply: lee_wpmul2r; first exact: measure_nonnegative.
  by rewrite lee_fin.
move=> rho rho_range.
set g := gamma^-1.
have g0 : 0 < g by rewrite invr_gt0.
have half_g : (2 * gamma)^-1 = 2^-1 * g by rewrite invfM.
have e1_bounds : 0 < epsilon1 < gamma^-1.
  by rewrite e1_pos /=; move: e1_gamma; rewrite half_g -/g => e1_gamma; lra.
have := @menne2009_2_5_open R h25 m n gamma epsilon1 n0 gamma0 iso e1_bounds U V x (2 * r).
rewrite /= => lower.
have := lower (@menne_ball_union_is_open C (2 * r)) integral_V bounded_V r2
  (menne_3_15_center_ball Cx) support_x (fun t ht => (good t ht).1) rho rho_range.
apply: le_trans; rewrite lee_fin.
have omega0 : 0 < omega := (euclidean_unit_ball_volumeE R n).2.
have h1 : delta5 * omega <= ((2 * gamma * n%:R)^-1) ^+ n.
  by have := ler_wpM2r (ltW omega0) delta5_le; rewrite divfK ?gt_eqF.
have n_pos : 0 < n%:R :> R by rewrite ltr0n.
have h2 : (2 * gamma * n%:R)^-1 <= (g - epsilon1) / n%:R.
  rewrite invfM half_g; apply: ler_wpM2r; first by rewrite invr_ge0 ltW.
  by move: e1_gamma; rewrite half_g => e1_gamma; lra.
have h3 : ((2 * gamma * n%:R)^-1) ^+ n <= ((g - epsilon1) / n%:R) ^+ n.
  rewrite ler_pXn2r // nnegrE; first by rewrite invr_ge0 ltW // !mulr_gt0.
  apply: le_trans h2; by rewrite invr_ge0 ltW // !mulr_gt0.
apply: ler_wpM2r; first by rewrite exprn_ge0 // ltW //; case/andP: rho_range.
exact: le_trans h1 h3.
Qed.

End ApproximationAPoints.
