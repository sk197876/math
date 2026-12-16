(** Menne (2010), 3.14 and Lemma 3.15 (approximation by Q valued
    functions), pp. 389–391. The file contains the notation of 3.14 and
    the statement of Lemma 3.15. Its proof is given in other files.

    3.14. If m, n ∈ N and T ∈ G(n+m, n), there are orthogonal
    projections π : R^{n+m} → R^n and σ : R^{n+m} → R^m with T = im π^*
    and π ∘ σ^* = 0 ([menne_3_14_projections]). For a ∈ R^{n+m},
    0 < r < ∞ and 0 < h ≤ ∞ the closed cylinder is
    C(T, a, r, h) = {x : |T(x − a)| ≤ r and |T^⊥(x − a)| ≤ h}
    ([menne_cylinder]).

    Lemma 3.15. Suppose m, n, Q ∈ N, 0 < L < ∞, 1 ≤ M < ∞, and
    0 < δ_i ≤ 1 for i ∈ {1, …, 5} with δ_5 ≤ (2γ_n n)^{-n}/ω_n. Then there
    exists a positive, finite number ε with the following property. If
    a, r, h, T, π and σ are as in 3.14, h > 2δ_4 r,
    U = {x : dist(x, C(T, a, r, h)) < 2r}, μ is an integral n varifold in
    U with locally bounded first variation,
      (Q − 1 + δ_1) ω_n r^n ≤ μ(C(T, a, r, h)) ≤ (Q + 1 − δ_2) ω_n r^n,
      μ(C(T, a, r, h + δ_4 r) ∖ C(T, a, r, h − 2δ_4 r)) ≤ (1 − δ_3) ω_n r^n,
      μ(U) ≤ M ω_n r^n,
    0 < ε_1 ≤ ε, B is the set of x ∈ C(T, a, r, h) with θ^{*n}(μ, x) > 0
    and a bad ball B̄_ρ(x), 0 < ρ < 2r, for ε_1 ([menne_3_15_bad_set]),
    and H is the set of x ∈ C(T, a, r, h) with the two smallness
    conditions for ε on B_{2r}(x) and μ(B̄_ρ(x)) ≥ δ_5 ω_n ρ^n for
    0 < ρ < 2r ([menne_3_15_H]), then there exist an L^n measurable
    Y ⊆ R^n and f : Y → Q_Q(R^m) with the seven properties (1)–(7)
    displayed in [menne_3_15_statement].

    The number γ_n. Its finiteness is not settled in this development. As
    in DensityLowerBoundStatement.v, the statement is made for every
    γ > 0 with the inequality of 3.3 in the codimension m
    ([menne_3_3_isoperimetric_property]), with γ in place of γ_n in the
    hypothesis δ_5 ≤ (2γ n)^{-n}/ω_n. Menne's lemma is the instance
    γ = γ_n once γ_n is known to be finite.

    Correction of (2) and (4). Menne asserts σ(A ∩ spt μ) ⊆ B̄_{h−δ_4 r}(σ(a))
    in (2) and A ∩ spt μ ⊆ H in (4). Both inclusions fail at points of
    A ∩ spt μ with θ^{*n}(μ, x) = 0, which B does not contain. Example
    (n = 2, m = 1, Q = 1, a = 0, r = h = 1, T = R^2 × {0}): μ is H^2 on
    T plus H^2 on the spheres of radius 4^{-k} centred at
    x_0 + 2^{-k} e_1, k ≥ k_0, where x_0 = (0, 0, 4/5). Then μ is an
    integral varifold with locally bounded first variation, the mass
    hypotheses hold for small δ_i once k_0 is large, x_0 ∈ spt μ and
    θ^{*2}(μ, x_0) = 0. So x_0 ∈ A ∩ spt μ, x_0 ∉ H, and
    |σ(x_0)| = 4/5 > h − δ_4 for δ_4 = 2/5. The proof in the paper uses
    θ_*^n(μ, x) ≥ δ_3/2 for x ∈ A ∩ spt μ, which Lemma 3.4 gives only
    when x has the good balls, that is when θ^{*n}(μ, x) > 0. The
    statement below therefore asserts both inclusions for
    A ∩ spt μ ∩ {x : θ^{*n}(μ, x) > 0}. The proof of the remaining
    conclusions in the paper goes through with this set in place of
    A ∩ spt μ.

    Representation. As in MultilayerStatements.v: μ is a varifold V in U
    ([is_local_integral_varifold]); its weight is [local_varifold_weight],
    ‖δμ‖ is [allard_local_total_first_variation], locally bounded first
    variation is [menne_locally_bounded_variation], and
    ∫ |T_ξ μ − T| dμ(ξ) is [menne_local_tilt]. The set U is written
    ⋃_{c ∈ C} B_{2r}(c) ([menne_ball_union]), which is
    {x : dist(x, C) < 2r}. The height h is an extended real, as h = ∞ is
    allowed; T^⊥ v is v − T v. The adjoints π^*, σ^* are quantified in
    [menne_3_14_projections]. Q_Q(R^m) is [menne_multiple_point_space]
    with the metric G ([menne_matching_distance]); a function f : Y → Q_Q(R^m)
    is a total map of which only the values on Y matter. Lip f is the
    least Lipschitz constant Lf of f on Y. ‖f(y)‖ is
    [menne_multiple_point_mass], and σ_#(θ^n(μ, ·) H^0 ⌞ A(y))(S) is the
    sum of θ^n(μ, x) over x ∈ A(y) with σ(x) ∈ S; (2) asserts that θ^n(μ, x)
    exists for x ∈ A(y). In (4), θ^n(μ, x_2) ∈ N says that the density
    exists and is a positive integer. In (6), P is the measure with density
    x ↦ θ^0(‖S‖, σ(x)) = (multiplicity of S at σ(x)) with respect to H^n
    ([menne_qvalued_plane]); dist(·, spt P) is any function with the
    infimum laws of Federer 2.2.10 (it is unique); the norms are Federer's
    [measure_lp_norm] and [measure_essential_norm] of 2.4.12, and the
    supremum over H is stated pointwise. In (7), the affine function
    ap A f(y) is represented by its sheets, values and linear parts in the
    increment v = x − y ([menne_affine_multiple_point]); (a) asserts the
    approximate affine model of Menne 2.2 and the equality of linear parts
    of coinciding sheets for every representation; ‖ap A f(y)‖ is
    [menne_affine_metric_slope] at the base point; T_x μ is Allard’s
    [approximate_tangent_plane] (Federer’s Tan^n(μ, x) when it is an
    n plane); Tan is Federer’s [norm_tangent_cone] (3.1.21) in
    R^n × R^m with the Euclidean norm ([menne_join_norm]); ‖·‖ in (c) and
    (d) is the operator norm [euclidean_operator_norm]. In (7)(d) the
    maximum over the finite set π^{-1}({y}) ∩ H is attained, and the
    inequality is stated for a maximising point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerMetric InnerNorm Hom HomInner AdjointUP OrthogonalMaps MetricClosedBalls
  CoveringFamilyUP MetricDensities PartialFunctionUP PartialFunctionBasic MeasureUP
  MeasureAlmostUP MeasureSupport MeasureDensity MeasureRestriction SummableRealFunctionUP
  NonnegativeSum EuclideanBallVolume ExtendedPositivePower MetricSetDistanceUP
  MetricSubsetBackground TopologicalBorel EuclideanLebesgueDimensions LipschitzUP
  HausdorffMeasure MeasureLpNorm MeasureEssentialNorm TangentConeUP EuclideanHomOperator.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardLocalVarifolds AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultiplePointMass
  AffineMultiplePoints AffineMetricSlope MultilayerStatements DensityLowerBoundStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximationNotation.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation X := (inner_metric_space P).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation N := (inner_norm P).
Local Notation Nn := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation omega := (euclidean_unit_ball_volume R n).

(** Source for [menne_3_14_projections]: Menne (2010), 3.14, p. 389:
    π : R^{n+m} → R^n and σ : R^{n+m} → R^m are orthogonal projections,
    with adjoints π^* and σ^*, such that T = im π^* and π ∘ σ^* = 0. An
    orthogonal projection is the adjoint of an orthogonal injection
    (Federer 1.7.4). Definition. *)
Definition menne_3_14_projections (T : G) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)) :
    Prop :=
  exists (pis : Hom (R_n R n) E) (sigmas : Hom (R_n R m) E),
    [/\ is_orthogonal_map (@euclidean_inner_product R n) (@euclidean_inner_product R (n + m))
          (hom_as_linear pis) /\
        is_adjoint (@euclidean_inner_product R n) (@euclidean_inner_product R (n + m))
          (hom_as_linear pis) (hom_as_linear pi),
      is_orthogonal_map (@euclidean_inner_product R m) (@euclidean_inner_product R (n + m))
          (hom_as_linear sigmas) /\
        is_adjoint (@euclidean_inner_product R m) (@euclidean_inner_product R (n + m))
          (hom_as_linear sigmas) (hom_as_linear sigma),
      (forall z, (set_val T : Hom E E) z = z <-> range pis z) &
      (forall y, pi (sigmas y) = 0)].

(** Source for [menne_cylinder]: Menne (2010), 3.14, p. 389: the closed
    cylinder C(T, a, r, h) = {x : |T(x − a)| ≤ r and |T^⊥(x − a)| ≤ h},
    0 < h ≤ ∞, with T^⊥ v = v − T v. Definition. *)
Definition menne_cylinder (T : G) (a : X) (r : R) (h : \bar R) : set X :=
  [set x | N ((set_val T : Hom E E) (x - a)) <= r /\
    ((N ((x - a) - (set_val T : Hom E E) (x - a)))%:E <= h)%E].

(** Source for [menne_3_15_bad_set]: Menne (2010), Lemma 3.15, p. 390:
    B is the set of all x ∈ C(T, a, r, h) with θ^{*n}(μ, x) > 0 such that
    either ‖δμ‖(B̄_ρ(x)) > ε_1 μ(B̄_ρ(x))^{1−1/n} for some 0 < ρ < 2r, or
    ∫_{B̄_ρ(x)} |T_ξ μ − T| dμ(ξ) > ε_1 μ(B̄_ρ(x)) for some 0 < ρ < 2r.
    Definition. *)
Definition menne_3_15_bad_set (mu variation tilt : set X -> \bar R) (C : set X)
    (r epsilon1 : R) : set X :=
  [set x | C x /\ (0 < upper_metric_density n mu x)%E /\
    ((exists rho, 0 < rho < 2 * r /\
       (epsilon1%:E * extended_positive_power (mu (Ball x rho)) (1 - n%:R^-1) <
         variation (Ball x rho))%E) \/
     (exists rho, 0 < rho < 2 * r /\
       (epsilon1%:E * mu (Ball x rho) < tilt (Ball x rho))%E))].

(** Source for [menne_3_15_H]: Menne (2010), Lemma 3.15, p. 390: H is the
    set of all x ∈ C(T, a, r, h) such that
    ‖δμ‖(B_{2r}(x)) ≤ ε μ(B_{2r}(x))^{1−1/n},
    ∫_{B_{2r}(x)} |T_ξ μ − T| dμ(ξ) ≤ ε μ(B_{2r}(x)), and
    μ(B̄_ρ(x)) ≥ δ_5 ω_n ρ^n for 0 < ρ < 2r. Definition. *)
Definition menne_3_15_H (mu variation tilt : set X -> \bar R) (C : set X)
    (r epsilon delta5 : R) : set X :=
  [set x | C x /\
    (variation (metric_open_ball x (2 * r)) <=
      epsilon%:E * extended_positive_power (mu (metric_open_ball x (2 * r))) (1 - n%:R^-1))%E /\
    (tilt (metric_open_ball x (2 * r)) <= epsilon%:E * mu (metric_open_ball x (2 * r)))%E /\
    forall rho, 0 < rho < 2 * r -> ((delta5 * omega * rho ^+ n)%:E <= mu (Ball x rho))%E].

(** Source for [menne_3_15_gamma3]: Menne (2010), Lemma 3.15(3), p. 390:
    Γ_(3) = max{3 + 2Q + (12Q + 6) 5^n, 4(Q + 2)/δ_1}. Definition. *)
Definition menne_3_15_gamma3 (Q : nat) (delta1 : R) : R :=
  Num.max (3 + 2 * Q%:R + (12 * Q%:R + 6) * 5 ^+ n) (4 * (Q%:R + 2) / delta1).

(** Source for [menne_qvalued_plane]: Menne (2010), Lemma 3.15(6),
    p. 390: the Q valued plane P = (θ^0(‖S‖, ·) ∘ σ) H^n associated to
    S ∈ Q_Q(R^m) via σ. Here θ^0(‖S‖, v) = ‖S‖({v}) is the multiplicity of
    S at v. Definition. *)
Definition menne_qvalued_plane (Q : nat) (sigma : Hom E (R_n R m))
    (S : menne_multiple_point_space (inner_metric_space (@euclidean_inner_productP R m)) Q) :
    set X -> \bar R :=
  measure_with_density (@hausdorff_measure R X n)
    (real_total_integrand (fun x => (menne_multiplicity S (sigma x))%:R)).

End ApproximationNotation.

Section JoinNorm.
Variables (R : realType) (n m : nat).

(** Source for [menne_join_norm]: the Euclidean norm on R^n × R^m,
    |(v, w)| = (|v|^2 + |w|^2)^{1/2}, used for the tangent cone of the
    Q valued graph in Menne (2010), Lemma 3.15(7)(b). Definition. *)
Definition menne_join_norm (z : (R_n R n * R_n R m)%type) : R :=
  Num.sqrt (inner_norm (@euclidean_inner_productP R n) z.1 ^+ 2 +
    inner_norm (@euclidean_inner_productP R m) z.2 ^+ 2).

End JoinNorm.

Section ApproximationStatement.
Variable R : realType.
Local Notation E n m := (R_n R (n + m)).
Local Notation P n m := (@euclidean_inner_productP R (n + m)).
Local Notation X n m := (inner_metric_space (P n m)).
Local Notation Xn n := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation G n m := (projection_grassmann R (n + m) n).
Local Notation Loc n m W :=
  (@metric_subset R (grassmann_bundle R (n + m) n)
    (@grassmann_bundle_point R (n + m) n @^-1` W)).
Local Notation N n m := (inner_norm (P n m)).
Local Notation Nm m := (inner_norm (@euclidean_inner_productP R m)).
Local Notation omega n := (euclidean_unit_ball_volume R n).
Local Notation QQ m Q := (menne_multiple_point_space (Xn m) Q).

(** Source for [menne_3_15_given_fibres]: Menne (2010), Lemma 3.15(1)–(7),
    pp. 389–391. The conclusion at specified witnesses for the full
    base fibres and their Lipschitz function. *)
Definition menne_3_15_given_fibres (n m Q : nat) (Gamma6 lambda4 L delta1 delta4 delta5 : R)
    (a : X n m) (r : R) (h : \bar R) (T : G n m) (pi : Hom (E n m) (R_n R n))
    (sigma : Hom (E n m) (R_n R m))
    (V : set (Loc n m (menne_ball_union (menne_cylinder T a r h) (2 * r))) -> \bar R)
    (epsilon epsilon1 : R) (Y : set (Xn n)) (f : R_n R n -> QQ m Q) (Lf : R) : Prop :=
    let C := menne_cylinder T a r h in
    let U := menne_ball_union C (2 * r) in
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R (n + m) n U V in
    let tilt := menne_local_tilt T V in
    let B := menne_3_15_bad_set mu variation tilt C r epsilon1 in
    let A := C `\` B in
    let H := menne_3_15_H mu variation tilt C r epsilon delta5 in
    let Tm := (set_val T : Hom (E n m) (E n m)) in
    let Leb := @euclidean_lebesgue_measure R n in
    let base := metric_closed_ball (pi a : Xn n) r in
    let density := metric_density n mu in
    let upper := upper_metric_density n mu in
    let tangent := @approximate_tangent_plane R (n + m) n mu in
    measure_measurable Leb Y /\
    (* (1) *)
    [/\ Y `<=` base, is_least_metric_lipschitz_constant Y f Lf & Lf <= L] /\
    (* (2) *)
    [/\ borel_set A, borel_set B,
      (forall x, A x -> measure_support mu x -> (0 < upper x)%E ->
        ((Nm m (sigma x - sigma a))%:E <= h - (delta4 * r)%:E)%E) &
      forall y, Y y ->
        [/\ forall v, menne_qpoint_support (f y) v -> exists2 x, A x /\ pi x = y & sigma x = v,
          forall x, A x -> pi x = y -> exists t, partial_function_graph density x t &
          forall S : set (R_n R m), menne_multiple_point_mass R (f y) S =
            nonnegative_sum [set x | A x /\ pi x = y /\ S (sigma x)] upper]] /\
    (* (3) *)
    (let C3 := base `\` (Y `\` (pi @` B)) in
     let D := C `&` (pi @^-1` C3) in
     (Leb C3 + mu D <= (menne_3_15_gamma3 n Q delta1)%:E * mu B)%E) /\
    (* (4) *)
    [/\ forall x1, H x1 ->
        ((Nm m (sigma (x1 - a)))%:E <= h - (delta4 * r)%:E)%E /\
        forall y, Y y -> metric_closed_ball (pi x1 : Xn n) (lambda4 * r) y ->
          exists2 x2, A x2 /\ pi x2 = y &
            (exists k : nat, (0 < k)%N /\ partial_function_graph density x2 (k%:R)%:E) /\
            N n m ((x2 - x1) - Tm (x2 - x1)) <= L * N n m (Tm (x2 - x1)),
      (forall x, A x -> measure_support mu x -> (0 < upper x)%E -> H x) &
      [set (pi x, sigma x) | x in H `&` pi @^-1` Y] = menne_qvalued_graph Y f] /\
    (* (5) *)
    (Leb (closure Y `\` Y) = 0 /\ mu (H `&` pi @^-1` (closure Y `\` Y)) = 0) /\
    (* (6) *)
    (forall (q : R) (S : QQ m Q) (d : X n m -> R),
      let g := fun y => mdist (f y) S in
      (Leb (base `\` Y) <= ((1 / 2) * omega n * (lambda4 * r / 6) ^+ n)%:E)%E -> 1 <= q ->
      is_metric_set_distance (measure_support (menne_qvalued_plane sigma S)) d ->
      (measure_lp_norm (measure_restrict mu H) Num.norm q (partial_function_total d) <=
        ((12 : R) ^+ n.+1 * Q%:R)%:E *
          (measure_lp_norm (measure_restrict Leb Y) Num.norm q (partial_function_total g) +
            Gamma6%:E * extended_positive_power (Leb (base `\` Y)) (q^-1 + n%:R^-1)))%E /\
      forall x, H x ->
        ((d x)%:E <=
          measure_essential_norm (measure_restrict Leb Y) Num.norm (partial_function_total g) +
          2%:E * extended_positive_power (Leb (base `\` Y) * ((omega n)^-1)%:E) n%:R^-1)%E) /\
    (* (7) *)
    measure_almost_everywhere_on Leb Y [set y |
      exists (values : 'I_Q -> R_n R m) (linear : 'I_Q -> Hom (R_n R n) (R_n R m)),
        let g := menne_affine_multiple_point values linear in
        let slope := menne_affine_metric_slope values linear 0 in
        [/\ menne_approximate_affine_model Y f y g /\
            (forall (values' : 'I_Q -> R_n R m) (linear' : 'I_Q -> Hom (R_n R n) (R_n R m)),
              (forall v, menne_affine_multiple_point values' linear' v = g v) ->
              menne_equal_base_linear_parts values' linear'),
          forall x, H x -> pi x = y -> exists S : G n m,
            partial_function_graph tangent x S /\
            [set (pi v, sigma v) | v in range (set_val S : Hom (E n m) (E n m))] =
              norm_tangent_cone (@menne_join_norm R n m)
                (menne_qvalued_graph setT (fun z => g (z - y))) (y, sigma x),
          forall x (S : G n m), H x -> pi x = y -> partial_function_graph tangent x S ->
            ((euclidean_operator_norm ((set_val S : Hom (E n m) (E n m)) - Tm))%:E <= slope)%E &
          exists2 x, H x /\ pi x = y & exists2 S : G n m, partial_function_graph tangent x S &
            (slope * slope <= (Q%:R * (1 + Lf ^+ 2) *
              euclidean_operator_norm ((set_val S : Hom (E n m) (E n m)) - Tm) ^+ 2)%:E)%E]].

(** The quantifiers and hypotheses of Lemma 3.15, pp. 389–390.
    Menne (2012), 3.14, uses these hypotheses and retains the construction
    of the fibres, including the null exceptional set. *)
Definition menne_3_15_with_conclusion
    (conclusion : forall (n m Q : nat) (Gamma6 lambda4 L delta1 delta4 delta5 : R)
      (a : X n m) (r : R) (h : \bar R) (T : G n m) (pi : Hom (E n m) (R_n R n))
      (sigma : Hom (E n m) (R_n R m))
      (V : set (Loc n m (menne_ball_union (menne_cylinder T a r h) (2 * r))) -> \bar R)
      (epsilon epsilon1 : R), Prop) : Prop :=
  forall n : nat, (0 < n)%N ->
  exists Gamma6 : R, 0 < Gamma6 /\
  forall delta2 delta4 : R, 0 < delta2 <= 1 -> 0 < delta4 <= 1 ->
  exists lambda4 : R, 0 < lambda4 < 1 /\
  forall (m Q : nat) (gamma L M delta1 delta3 delta5 : R),
    (0 < m)%N -> (0 < Q)%N -> 0 < gamma -> menne_3_3_isoperimetric_property n m gamma ->
    0 < L -> 1 <= M -> 0 < delta1 <= 1 -> 0 < delta3 <= 1 -> 0 < delta5 <= 1 ->
    delta5 <= ((2 * gamma * n%:R)^-1) ^+ n / omega n ->
  exists epsilon : R, 0 < epsilon /\
  forall (a : X n m) (r : R) (h : \bar R) (T : G n m) (pi : Hom (E n m) (R_n R n))
      (sigma : Hom (E n m) (R_n R m))
      (V : set (Loc n m (menne_ball_union (menne_cylinder T a r h) (2 * r))) -> \bar R)
      (epsilon1 : R),
    let C := menne_cylinder T a r h in
    let U := menne_ball_union C (2 * r) in
    let mu := local_varifold_weight V in
    0 < r -> (0 < h)%E -> menne_3_14_projections T pi sigma -> ((2 * delta4 * r)%:E < h)%E ->
    is_local_integral_varifold V -> menne_locally_bounded_variation V ->
    (((Q%:R - 1 + delta1) * omega n * r ^+ n)%:E <= mu C)%E ->
    (mu C <= ((Q%:R + 1 - delta2) * omega n * r ^+ n)%:E)%E ->
    (mu (menne_cylinder T a r (h + (delta4 * r)%:E)%E `\`
        menne_cylinder T a r (h - (2 * delta4 * r)%:E)%E) <=
      ((1 - delta3) * omega n * r ^+ n)%:E)%E ->
    (mu U <= (M * omega n * r ^+ n)%:E)%E ->
    0 < epsilon1 <= epsilon ->
    conclusion n m Q Gamma6 lambda4 L delta1 delta4 delta5 a r h T pi sigma V epsilon epsilon1.

(** Source for [menne_3_15_statement]: Menne (2010), Lemma 3.15,
    pp. 389–391, with the parameter γ for γ_n and the corrected
    inclusions in (2) and (4) described in the header. The constant
    Γ_(6) depends only on n and λ_(4) only on n, δ_2 and δ_4. Exact
    statement up to the stated changes. *)
Definition menne_3_15_statement : Prop :=
  menne_3_15_with_conclusion
    (fun n m Q Gamma6 lambda4 L delta1 delta4 delta5 a r h T pi sigma V epsilon epsilon1 =>
      exists (Y : set (Xn n)) (f : R_n R n -> QQ m Q) (Lf : R),
      @menne_3_15_given_fibres n m Q Gamma6 lambda4 L delta1 delta4 delta5 a r h T pi sigma V
        epsilon epsilon1 Y f Lf).

End ApproximationStatement.
