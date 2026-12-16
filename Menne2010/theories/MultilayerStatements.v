(** Menne (2010), Lemmas 3.11 and 3.12, pp. 384–389. The file contains
    the exact statements of the two multilayer lemmas, together with the
    notation shared with Lemma 3.15. Another track proves them from
    Lemma 3.6, Lemma 3.9, Remark 3.10 and Allard 6.4; the proof of
    Lemma 3.15 uses them as hypotheses.

    Representation. Menne writes μ for an integral n varifold in an open
    set W of R^{n+m} with locally bounded first variation. It is
    formalised as a varifold V in W in the sense of
    [is_local_integral_varifold] (Allard 3.5 with M = W). The weight μ is
    [local_varifold_weight], a measure over R^{n+m} vanishing off W; for
    points of W its densities, support and ball masses are those of the
    measure on W. The total variation ‖δμ‖ is
    [allard_local_total_first_variation]. Its local boundedness is the
    finiteness on compact subsets of W. The tilt integral
    ∫_{B̄_ρ(x)} |T_ξ μ − T| dμ(ξ) is written as the varifold integral
    ∫_{B̄_ρ(x) × G(n+m, n)} |S − T| dV(ξ, S) ([menne_tilt_measure]), as
    in Menne (2012), 3.14. The two agree for rectifiable varifolds by
    Allard 3.5(1)(b). The norm |·| on Hom(R^{n+m}, R^{n+m}) is the
    Hilbert norm of the usual inner product, as in Menne’s introduction.
    The power μ(B̄_ρ(x))^{1−1/n} is [extended_positive_power], with the
    convention 0^0 = 1 of Lemma 3.9.

    The sums Σ_{x ∈ X} θ(x) of nonnegative extended reals over arbitrary
    sets are Federer’s [nonnegative_sum] (2.1.1(3)). In 3.12 the
    hypothesis θ^n(μ, x) ∈ N for x ∈ X makes the density exist on X; the
    sum Σ_{x ∈ X} θ^n(μ, x) is then written with the upper density. The
    distance dist(ξ, X) is any function with the infimum laws of
    Federer 2.2.10 ([is_metric_set_distance]); such a function is unique.
    The number λ of 3.12 is quantified with its defining equation; the
    powers with exponent n/2 are [real_power]. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerMetric InnerNorm Hom HomInner MetricClosedBalls CoveringFamilyUP MetricDensities
  PartialFunctionUP MeasureUP MeasureSupport MeasureDensity MeasurePushforward
  SummableRealFunctionUP NonnegativeSum EuclideanBallVolume ExtendedPositivePower RealPower
  MetricSetDistanceUP MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MenneVarifoldNotation.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R (n + m) n).
Local Notation pi := (@grassmann_bundle_point R (n + m) n).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation hilbert := (hom_norm P P (@coordinate_basisP R (n + m))).

(** Source for [menne_tilt_weight]: Menne (2010), p. 370: |S − T| for
    S, T ∈ G(n+m, n), with S identified with the orthogonal projection
    onto S and |·| the norm induced by the inner product on
    Hom(R^{n+m}, R^{n+m}). Definition. *)
Definition menne_tilt_weight (T : G) (z : GB) : R :=
  hilbert ((set_val z.2 : Hom E E) - set_val T).

(** Source for [menne_tilt_measure]: Menne (2010), 3.2–3.15: the measure
    A ↦ ∫_{A × G(n+m, n)} |S − T| dV(ξ, S) over R^{n+m}, written
    ∫_A |T_ξ μ − T| dμ(ξ) in the paper. Definition. *)
Definition menne_tilt_measure (T : G) (V : set GB -> \bar R) : set X -> \bar R :=
  measure_pushforward pi
    (measure_with_density V (real_total_integrand (menne_tilt_weight T))).

(** Source for [menne_local_tilt]: the tilt measure of a varifold V in an
    open set W, computed from its image in G_n(R^{n+m}). Definition. *)
Definition menne_local_tilt (T : G) (W : set X) (V : set (L W) -> \bar R) :
    set X -> \bar R :=
  menne_tilt_measure T (@allard_local_to_ambient R (n + m) n W V).

(** Source for [menne_locally_bounded_variation]: Menne (2010), p. 370:
    μ is of locally bounded first variation in W if ‖δμ‖ is a Radon
    measure on W, here finiteness of ‖δμ‖ on the compact subsets of W.
    Definition. *)
Definition menne_locally_bounded_variation (W : set X) (V : set (L W) -> \bar R) : Prop :=
  forall K : set X, compact K -> K `<=` W ->
    (@allard_local_total_first_variation R (n + m) n W V K < +oo)%E.

(** Source for [menne_ball_union]: the open set ⋃_{x ∈ X} B_r(x) of
    Lemmas 3.6, 3.11 and 3.12. Definition. *)
Definition menne_ball_union (Xs : set X) (r : R) : set X :=
  \bigcup_(x in Xs) metric_open_ball x r.

(** Source for [menne_good_ball]: the two smallness conditions of
    Lemmas 3.2–3.12 on a closed ball B̄_ρ(x):
    ‖δμ‖(B̄_ρ(x)) ≤ ε μ(B̄_ρ(x))^{1−1/n} and
    ∫_{B̄_ρ(x)} |T_ξ μ − T| dμ(ξ) ≤ ε μ(B̄_ρ(x)). Definition. *)
Definition menne_good_ball (mu variation tilt : set X -> \bar R) (epsilon : R)
    (x : X) (rho : R) : Prop :=
  (variation (metric_closed_ball x rho) <=
    epsilon%:E * extended_positive_power (mu (metric_closed_ball x rho)) (1 - n%:R^-1))%E /\
  (tilt (metric_closed_ball x rho) <= epsilon%:E * mu (metric_closed_ball x rho))%E.

(** Source for [menne_cone_part]: {y ∈ B_t(c) : |T(y − x)| > s |y − x|},
    the part of an open ball in the open cone of opening s around the
    plane x + T; Lemmas 3.2, 3.11 and 3.12. Definition. *)
Definition menne_cone_part (T : G) (s : R) (x c : X) (t : R) : set X :=
  [set y | mdist c y < t /\
    s * inner_norm P (y - x) < inner_norm P ((set_val T : Hom E E) (y - x))].

End MenneVarifoldNotation.

Section MultilayerStatements.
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

(** Source for [menne_3_11_statement]: Menne (2010), Lemma 3.11
    (multilayer monotonicity with variable offset), p. 384: suppose
    m, n, Q ∈ N, 0 ≤ M < ∞, δ > 0 and 0 ≤ s < 1. Then there is
    0 < ε < ∞ such that, if X ⊆ R^{n+m}, T ∈ G(n+m, n), 0 ≤ d < ∞,
    0 < r < ∞, 0 < t < ∞, f : X → R^{n+m},
      |T(y − x)| ≤ s|y − x|, |T(f(y) − f(x))| ≤ s|f(y) − f(x)|,
      f(x) − x ∈ B̄_d(0) ∩ T, d ≤ Mt, d + t ≤ r   for x, y ∈ X,
    μ is an integral n varifold in ⋃_{x ∈ X} B_r(x) with locally bounded
    first variation,
      Σ_{x ∈ X} θ_*^n(μ, x) ≥ Q − 1 + δ,
      μ(B_r(x)) ≤ M ω_n r^n   for x ∈ X ∩ spt μ,
    and the two smallness conditions hold on B̄_ρ(x) whenever 0 < ρ < r and
    x ∈ X ∩ spt μ, then
      μ(⋃_{x ∈ X} {y ∈ B_t(f(x)) : |T(y − x)| > s|y − x|}) ≥ (Q − δ) ω_n t^n.
    The map f is a map on R^{n+m} of which only the values on X matter.
    Exact statement. *)
Definition menne_3_11_statement : Prop :=
  forall (m n Q : nat) (M delta s : R),
    (0 < m)%N -> (0 < n)%N -> (0 < Q)%N -> 0 <= M -> 0 < delta -> 0 <= s < 1 ->
  exists epsilon : R, 0 < epsilon /\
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

(** Source for [menne_3_12_lambda]: Menne (2010), Lemma 3.12, p. 386:
    0 < λ < 1 is uniquely defined by
      (1 − λ^2)^{n/2} = (1 − δ_2) + ((s_0)^2 / (1 − (s_0)^2))^{n/2} λ^n.
    Definition of the defining property. *)
Definition menne_3_12_lambda (n : nat) (delta2 s0 lambda : R) : Prop :=
  0 < lambda < 1 /\
  real_power (1 - lambda ^+ 2) (n%:R / 2) =
    (1 - delta2) + real_power (s0 ^+ 2 / (1 - s0 ^+ 2)) (n%:R / 2) * lambda ^+ n.

(** Source for [menne_3_12_statement]: Menne (2010), Lemma 3.12, p. 386:
    suppose m, n, Q ∈ N, 0 < δ_1 ≤ 1, 0 < δ_2 ≤ 1, 0 ≤ s < 1,
    0 ≤ s_0 < 1, 0 ≤ M < ∞, and λ is as in [menne_3_12_lambda]. Then
    there is 0 < ε < ∞ such that, if X ⊆ R^{n+m}, T ∈ G(n+m, n),
    0 ≤ d < ∞, 0 < r < ∞, 0 < t < ∞, ζ ∈ R^{n+m},
      #T(X) = 1, ζ ∈ B̄_d(0) ∩ T, d ≤ Mt, d + t ≤ r,
    μ is an integral n varifold in ⋃_{x ∈ X} B_r(x) with locally bounded
    first variation,
      θ^n(μ, x) ∈ N for x ∈ X,
      Σ_{x ∈ X} θ^n(μ, x) = Q, μ(B_r(x)) ≤ M ω_n r^n for x ∈ X,
    the two smallness conditions hold on B̄_ρ(x) whenever 0 < ρ < r and
    x ∈ X, and
      μ(⋃_{x ∈ X} {y ∈ B_t(x + ζ) : |T(y − x)| > s_0 |y − x|})
        ≤ (Q + 1 − δ_2) ω_n t^n,
    then
    (1) μ(⋃_{x ∈ X} B̄_τ(x)) ≤ (Q + δ_1) ω_n τ^n whenever 0 < τ ≤ λt, and
    (2) if ξ ∈ R^{n+m}, dist(ξ, X) ≤ λt/2 and
        μ(B̄_ρ(ξ)) ≥ δ_1 ω_n ρ^n for 0 < ρ < δ_1 dist(ξ, X), then
        |T(ξ − x)| ≥ s|ξ − x| for some x ∈ X.
    Here N = {1, 2, …} and #T(X) = 1 says that X is nonempty and T is
    constant on X. Exact statement. *)
Definition menne_3_12_statement : Prop :=
  forall (m n Q : nat) (delta1 delta2 s s0 M lambda : R),
    (0 < m)%N -> (0 < n)%N -> (0 < Q)%N -> 0 < delta1 <= 1 -> 0 < delta2 <= 1 ->
    0 <= s < 1 -> 0 <= s0 < 1 -> 0 <= M -> menne_3_12_lambda n delta2 s0 lambda ->
  exists epsilon : R, 0 < epsilon /\
  forall (Xs : set (X n m)) (T : G n m) (d r t : R) (zeta : E n m)
      (V : set (L n m (menne_ball_union Xs r)) -> \bar R),
    let W := menne_ball_union Xs r in
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R (n + m) n W V in
    let tilt := menne_local_tilt T V in
    let Tm := (set_val T : Hom (E n m) (E n m)) in
    (exists x, Xs x) -> (forall x y, Xs x -> Xs y -> Tm x = Tm y) ->
    N n m zeta <= d -> Tm zeta = zeta -> 0 <= d -> 0 < r -> 0 < t -> d <= M * t ->
    d + t <= r ->
    is_local_integral_varifold V -> menne_locally_bounded_variation V ->
    (forall x, Xs x -> exists k : nat,
      (0 < k)%N /\ partial_function_graph (metric_density n mu) x (k%:R)%:E) ->
    nonnegative_sum Xs (upper_metric_density n mu) = (Q%:R)%:E ->
    (forall x, Xs x -> (mu (metric_open_ball x r) <= (M * omega n * r ^+ n)%:E)%E) ->
    (forall x rho, Xs x -> 0 < rho < r -> menne_good_ball mu variation tilt epsilon x rho) ->
    (mu (\bigcup_(x in Xs) menne_cone_part T s0 x (x + zeta)%R t) <=
      ((Q%:R + 1 - delta2) * omega n * t ^+ n)%:E)%E ->
    (forall tau, 0 < tau <= lambda * t ->
      (mu (\bigcup_(x in Xs) metric_closed_ball x tau) <=
        ((Q%:R + delta1) * omega n * tau ^+ n)%:E)%E) /\
    (forall (xi : X n m) (dist : X n m -> R), is_metric_set_distance Xs dist ->
      dist xi <= lambda * t / 2 ->
      (forall rho, 0 < rho < delta1 * dist xi ->
        ((delta1 * omega n * rho ^+ n)%:E <= mu (metric_closed_ball xi rho))%E) ->
      exists2 x, Xs x & s * N n m (xi - x) <= N n m (Tm (xi - x))).

End MultilayerStatements.
