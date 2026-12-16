(** MK2, Lemma 8.2, pp. 33–38: the assembled lemma.

    MK2 states: given m, n, Q ∈ N, L ∈ (0, ∞), M ∈ [1, ∞) and δ ∈ (0, 1/2),
    "there exists 0 < ε < ∞ such that the following holds", for the data
    (i)–(xvi); "then Lip f ≤ L and the following hold", namely (q), (r),
    (s), (t) and (u). The proof of the Lipschitz bound "chooses ε ≤ 1 by
    [Menne 2012, Lemma 5.7] with δ_1 = ⋯ = δ_5 = δ"; (q), (r) and (u) hold
    for every γ ∈ (0, 1]; (s) and (t) use the same ε.

    The present module combines the formalised parts:
    the Lipschitz bound and the first inequality of (s) from
    [mk2_8_2_lipschitz_core] and [mk2_8_2_s_first_core] (Section8LipschitzBound.v,
    Section8HoleEstimate.v); (q) from [mk2_8_2_q_large_scale]
    (BadSetGoodScales.v); (r) and the second inequality of (s) from
    [mk2_8_2_r_open_domain] (Section8LocalBadSetMass.v); (t) from
    [mk2_8_2_t_of] (Section8GradientAreaFormula.v); (u) from [mk2_8_2_u_a],
    [mk2_8_2_u_b] and [mk2_8_2_u_c] (Section8GraphTangentAngle.v,
    Section8GeometricTilt.v). The theorem [mk2_8_2] applies this
    assembly to the proved Menne (2012), Lemma 5.7(1)–(7).

    Divergences from MK2.
    - ε is the minimum of the number chosen by Menne (2012), 5.7 as in MK2
      and of the number supplied by [mk2_8_2_t_of]; both come from the same
      application of 5.7, but the formal (t) is stated with its own ε.
    - β(n) in (r) and (s) is the number Nb of disjoint families supplied
      by [mk2_8_2_r_open_domain]; it depends only on n. The number Γ of (t)
      is 1 + Γ_t^2 with Γ_t^2 = m Q (1 + L^2) + m L^2 (4 m N γ^{−2} Γ_(7))
      as in [mk2_8_2_t_of], where N is a number of disjoint families
      depending only on n; the inequality Γ^2 ≥ Γ_t^2 gives (t) with Γ. The
      number Γ of (u)(c) is 16 m N γ^{−2} of [mk2_8_2_u_c]. Both are
      functions of Q, L and γ, respectively of γ, chosen before the data.
    - (q) and (u)(b) express the bad balls of the conclusions as Codex
      does: (q) with extended-real inequalities, (u)(b) with the finite
      values [fine] of the measures of the closed balls, which are finite
      since the balls are compact subsets of U.
    - In (u) the hypothesis that W is open is omitted (the proofs do not
      use it), and p^* and q^* are any adjoints j and l of p and q; they
      coincide with the maps of 8.2(ii). Codex's (u) is stated for
      R^{n−m} with n arbitrary; with n = m + k the module rewrites
      n − m = k, which is the space R^k of the K2 setting. *)

From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerProductUP
  InnerMetric InnerNorm NormMetric Hom Bilinear AdjointUP AdjointLaws OrthogonalMaps
  FiniteCoordinates HomInner EuclideanHomOperator MetricSubsetBackground MeasureUP MeasureBasic
  MeasurePushforward MeasureDensity RadonMeasureUP ContinuousRadonDensity MetricClosedBalls
  CoveringFamilyUP EuclideanClosedBallCompact MetricDensities RealPower ExtendedPositivePower
  EuclideanLebesgueDimensions NormDifferentialUP NormClassOneUP TangentConeUP
  EuclideanBallVolume SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements
  ApproximationStatement.
From Menne2012 Require Import ApproximationBadSet BadFibreRegions Lemma57Statement Lemma57Gamma.
From MK2 Require Import BadSetGoodScales HeightCylinderGeometry Section8TiltMeasures
  Section8LocalBadSetMass
  Section8HoleRegions Section8GraphTangentAngle Section8FieldTiltMeasures
  Section8GeometricTilt Section8LemmaSetting Section8LipschitzBound Section8HoleEstimate
  Section8GradientL2 Section8GradientAreaFormula.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Lemma82.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation Em := (R_n R m).
Local Notation Ek := (R_n R k).
Local Notation P := (@euclidean_inner_product R (m + k)).
Local Notation Pm := (@euclidean_inner_product R m).
Local Notation Pk := (@euclidean_inner_product R k).
Local Notation hP := (@euclidean_inner_productP R (m + k)).
Local Notation hPm := (@euclidean_inner_productP R m).
Local Notation hPk := (@euclidean_inner_productP R k).
Local Notation X := (inner_metric_space hP).
Local Notation Xm := (inner_metric_space hPm).
Local Notation Xk := (inner_metric_space hPk).
Local Notation N := (inner_norm hP).
Local Notation Nm := (inner_norm hPm).
Local Notation Nk := (inner_norm hPk).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation QQ Q := (menne_multiple_point_space Xk Q).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation exponent := (1 - (m%:R : R)^-1).
Local Notation ON := (@euclidean_operator_norm R (m + k) (m + k)).
Local Notation Hilbert := (hom_norm hP hP (@coordinate_basisP R (m + k))).
Local Notation Tan S a := (norm_tangent_cone N S a).

(** Source for [mk2_8_2_q_conclusion]: MK2, Lemma 8.2(q), p. 34: for
    z ∈ B(0, 2r) and ρ ∈ (0, 2r) with ρ ≥ 2|z|,
    ‖δV‖(B(z, ρ)) < γ ‖V‖(B(z, ρ))^{1−1/m} and
    ∫_{B(z, ρ) × G(n, m)} |S − T| dV(ξ, S) < γ ‖V‖(B(z, ρ)); "in
    particular, if s ∈ (0, 2r) and s' = min{s, r}", then B ∩ B(0, s) is
    the bad set defined with ρ ∈ (0, 2s') in place of ρ ∈ (0, 2r), within
    B(0, s). Definition. *)
Definition mk2_8_2_q_conclusion (gamma r : R) (h : \bar R) (T : G) (U : set X)
    (V : set (Loc U) -> \bar R) : Prop :=
  let mu := local_varifold_weight V in
  let variation := @allard_local_total_first_variation R (m + k) m U V in
  let tilt := menne_local_tilt T V in
  let C := menne_cylinder T 0 r h in
  (forall (z : X) rho, Ball 0 (2 * r) z -> 0 < rho < 2 * r -> 2 * N z <= rho ->
    (variation (Ball z rho) <
      gamma%:E * extended_positive_power (mu (Ball z rho)) exponent)%E /\
    (tilt (Ball z rho) < gamma%:E * mu (Ball z rho))%E) /\
  forall s, 0 < s < 2 * r ->
    menne_3_15_bad_set mu variation tilt C r gamma `&` Ball 0 s =
      menne_3_15_bad_set mu variation tilt C (Num.min s r) gamma `&` Ball 0 s.

(** Source for [mk2_8_2_r_conclusion]: MK2, Lemma 8.2(r), p. 35: "for
    s ∈ (0, 2r) we have ‖V‖(B ∩ B(0, s)) ≤ 4 m β(n) γ^{−2} Ξ(s)", with the
    number Nb in place of β(n). Definition. *)
Definition mk2_8_2_r_conclusion (Nb : nat) (gamma r : R) (h : \bar R) (T : G) (U : set X)
    (V : set (Loc U) -> \bar R) : Prop :=
  let mu := local_varifold_weight V in
  let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
    (menne_local_tilt T V) (menne_cylinder T 0 r h) r gamma in
  forall s, 0 < s < 2 * r ->
    (mu (B `&` Ball 0%R s) <= (4 * m%:R * Nb%:R / gamma ^+ 2)%:E * mk2_8_2_Xi T V s)%E.

(** Source for [mk2_8_2_s_conclusion]: MK2, Lemma 8.2(s), p. 35: under
    the additional hypotheses 0 ∈ X, f(0) = Q[[0]], L ≤ δ/2 and
    ‖V‖(C(T, 0, s, δs)) ≥ (Q − 1/4) α(m) s^m for 0 < s ≤ r/2, whenever
    0 < s ≤ r/2, L^m(B(0, s) ∖ X) + ‖V‖(A ∩ C(T, 0, s, δs) ∩
    p^{−1}[B(0, s) ∖ X]) ≤ Γ_(7) ‖V‖(B ∩ C(T, 0, s, δs))
    ≤ 4 m β(n) γ^{−2} Γ_(7) Ξ(2s), with the number Nb in place of β(n).
    Definition. *)
Definition mk2_8_2_s_conclusion (Nb Q : nat) (L delta gamma r : R) (h : \bar R) (T : G)
    (p : Hom E Em) (U : set X) (V : set (Loc U) -> \bar R) (f : Em -> QQ Q) : Prop :=
  let C := menne_cylinder T 0 r h in
  let mu := local_varifold_weight V in
  let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
    (menne_local_tilt T V) C r gamma in
  let A := C `\` B in
  let X0 := mk2_8_2_X mu p A Q in
  let pm := (fun z : X => (p z : Xm)) in
  mk2_8_2_s_hypotheses L delta r T mu X0 f ->
  forall s, 0 < s <= r / 2 ->
    (Leb (metric_closed_ball (0%R : Xm) s `\` X0) +
      mu (A `&` menne_cylinder T 0%R s (delta * s)%:E `&`
        (pm @^-1` (metric_closed_ball (0%R : Xm) s `\` X0))) <=
      (menne2012_gamma7 R m Q)%:E * mu (B `&` menne_cylinder T 0%R s (delta * s)%:E))%E /\
    ((menne2012_gamma7 R m Q)%:E * mu (B `&` menne_cylinder T 0%R s (delta * s)%:E) <=
      (4 * m%:R * Nb%:R / gamma ^+ 2 * menne2012_gamma7 R m Q)%:E *
        mk2_8_2_Xi T V (2 * s))%E.

(** Source for [mk2_8_2_t_conclusion]: MK2, Lemma 8.2(t), p. 35: "under
    the additional hypotheses of (s), for s ∈ (0, r/2] there holds
    ‖Dg‖^2_{2;0,s} ≤ Γ^2 Ξ(2s)", with 1 ≤ Γ. Definition. *)
Definition mk2_8_2_t_conclusion (Gamma : R) (Q : nat) (L delta gamma r : R) (h : \bar R)
    (T : G) (p : Hom E Em) (U : set X) (V : set (Loc U) -> \bar R) (f : Em -> QQ Q)
    (g : Em -> Ek) : Prop :=
  let C := menne_cylinder T 0 r h in
  let mu := local_varifold_weight V in
  let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
    (menne_local_tilt T V) C r gamma in
  let X0 := mk2_8_2_X mu p (C `\` B) Q in
  1 <= Gamma /\
  (mk2_8_2_s_hypotheses L delta r T mu X0 f ->
    forall s, 0 < s <= r / 2 ->
      (measure_with_density Leb (real_total_integrand (mk2_8_2_energy_density g))
          (metric_closed_ball (0%R : Xm) s) <=
        (Gamma ^+ 2)%:E * mk2_8_2_Xi T V (2 * s))%E).

(** Source for [mk2_8_2_u_conclusion]: MK2, Lemma 8.2(u), p. 35: for
    s ∈ (0, r/2), W containing B(0, 2^3 s), u : W → R^{n−m} of class C^1
    with Lip u ≤ γ (8m)^{−1/2}, w = p^* + q^* ∘ u and Σ = im w: (a)
    ‖T − Tan(Σ, w(x))‖ < (8m)^{−1/2} γ and |T − Tan(Σ, w(x))| < γ/2 for
    x ∈ W; (b) every z ∈ B ∩ B(0, 2s) satisfies Θ^{*m}(‖V‖, z) > 0 and,
    for some ρ ∈ (0, 4s], ‖δV‖(B(z, ρ)) > γ ‖V‖(B(z, ρ))^{1−1/m} or
    ∫_{B(z, ρ) × G(n, m)} |S − Tan(Σ, w(p(ξ)))| dV(ξ, S) > (γ/2) ‖V‖(B(z, ρ));
    (c) ‖V‖(B ∩ C(T, 0, s, s)) ≤ Γ (‖δV‖(C(T, 0, 2^3 s, 2^3 s))^{m/(m−1)}
    + ∫_{C(T, 0, 2^3 s, 2^3 s) × G(n, m)} ‖S − Tan(Σ, w(p(ξ)))‖^2 dV(ξ, S)),
    with 1 ≤ Γ. Definition. *)
Definition mk2_8_2_u_conclusion (Gamma gamma r : R) (h : \bar R) (T : G) (p : Hom E Em)
    (q : Hom E Ek) (U : set X) (V : set (Loc U) -> \bar R) : Prop :=
  let M := @allard_local_to_ambient R (m + k) m U V in
  let mu := local_varifold_weight V in
  let variation := @allard_local_total_first_variation R (m + k) m U V in
  let C := menne_cylinder T 0 r h in
  let B := menne_3_15_bad_set mu variation (menne_local_tilt T V) C r gamma in
  1 <= Gamma /\
  forall (s : R) (W : set Em) (u : Em -> Ek) (j : Hom Em E) (l : Hom Ek E),
    0 < s < r / 2 -> (forall y, Nm y <= 8 * s -> W y) -> norm_class_one Nm Nk W u ->
    (forall x y, W x -> W y ->
      Nk (u x - u y) <= (Num.sqrt (8 * m%:R))^-1 * gamma * Nm (x - y)) ->
    is_adjoint Pm P (hom_as_linear j) (hom_as_linear p) ->
    is_adjoint Pk P (hom_as_linear l) (hom_as_linear q) ->
    let w x := j x + l (u x) in
    let Sigma := w @` W in
    let tangent := (fun xi : X => mk2_plane_projection m (Tan Sigma (w (p xi)))) in
    let C8 := mk2_closed_cylinder T 0 (8 * s) (8 * s) in
    [/\ forall x, W x ->
        ON ((set_val T : Hom E E) - mk2_plane_projection m (Tan Sigma (w x))) <
          (Num.sqrt (8 * m%:R))^-1 * gamma /\
        Hilbert ((set_val T : Hom E E) - mk2_plane_projection m (Tan Sigma (w x))) < gamma / 2,
      B `&` Ball 0 (2 * s) `<=`
        [set z | C z /\ Ball 0 (2 * s) z /\ (0 < upper_metric_density m mu z)%E /\
          exists rho, 0 < rho <= 4 * s /\
            (menne_variation_bad_ball mu variation m gamma z rho \/
             gamma / 2 * fine (mu (Ball z rho)) <
               fine (mk2_field_hilbert_tilt tangent M (Ball z rho)))] &
      (mu (B `&` mk2_closed_cylinder T 0%R s s) <=
        Gamma%:E * (extended_positive_power (variation C8) exponent^-1 +
          mk2_field_squared_tilt tangent M C8))%E].

(** Source for [mk2_8_2_centred_fine]: MK2, Lemma 8.2(iii) and
    (xii)–(xiv), p. 34: ‖V‖, ‖δV‖ and the tilt measure are measures, finite
    on closed balls contained in U, and (xii)–(xiv) hold in the form of
    finite values used by Codex's (q), (r) and (u), with the normalisation
    α(m) Θ^m(‖V‖, 0). Supporting lemma. *)
Lemma mk2_8_2_centred_fine (Q : nat) (M delta gamma r : R) (h : \bar R) (T : G)
    (p : Hom E Em) (q : Hom E Ek) (U : set X) (V : set (Loc U) -> \bar R) :
  mk2_8_2_data Q M delta r h T p q V -> mk2_8_2_centred gamma r T V ->
  let mu := local_varifold_weight V in
  let variation := @allard_local_total_first_variation R (m + k) m U V in
  let tilt := menne_local_tilt T V in
  [/\ is_measure mu, is_measure variation, is_measure tilt,
    forall (z : X) t, Ball z t `<=` U ->
      (mu (Ball z t) < +oo /\ variation (Ball z t) < +oo /\ tilt (Ball z t) < +oo)%E &
    exists2 c : R, 0 < c &
      [/\ forall t, 0 < t < 4 * r ->
          (1 - 1 / 2) * (c * t ^+ m) <= fine (mu (Ball 0 t)) /\
          fine (mu (Ball 0 t)) <= (1 + 1 / 2) * (c * t ^+ m),
        forall t, 0 < t < 4 * r ->
          fine (variation (Ball 0 t)) <
            (gamma / 4 ^+ m.+1) * real_power (fine (mu (Ball 0 t))) exponent &
        forall t, 0 < t < 4 * r ->
          fine (tilt (Ball 0 t)) < (gamma / 4 ^+ m.+1) * fine (mu (Ball 0 t))]].
Proof.
move=> data [variation_c tilt_c [theta [theta_pos _ ratio]]] mu variation tilt.
have [_ _ [_ _ sub_ball integral_V bounded_V] _ _] := data.
have is_V := integral_V.1.
pose Mv := @allard_local_to_ambient R (m + k) m U V.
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
split=> //.
exists (omega * theta); first by rewrite mulr_gt0 // (euclidean_unit_ball_volumeE R m).2.
split.
- move=> t t_range.
  have [mu_fin _] := finite_ball 0 t (centred_sub t (andP t_range).2).
  have mu_num := fin_num_of mu _ measure_mu mu_fin.
  have [lower upper] := ratio t t_range.
  rewrite -/mu in lower upper.
  rewrite -(fineK mu_num) !lee_fin [omega * _ * theta]mulrAC in lower upper.
  by split.
- move=> t t_range.
  have [mu_fin [variation_fin _]] := finite_ball 0 t (centred_sub t (andP t_range).2).
  have mu_num := fin_num_of mu _ measure_mu mu_fin.
  have variation_num := fin_num_of variation _ measure_variation variation_fin.
  have := variation_c t t_range.
  rewrite -/mu -/variation -(fineK mu_num) -(fineK variation_num) /extended_positive_power.
  rewrite -EFinM lte_fin.
  by rewrite [gamma / _]mulrC.
- move=> t t_range.
  have [mu_fin [_ tilt_fin]] := finite_ball 0 t (centred_sub t (andP t_range).2).
  have mu_num := fin_num_of mu _ measure_mu mu_fin.
  have tilt_num := fin_num_of tilt _ measure_tilt tilt_fin.
  have := tilt_c t t_range.
  rewrite -/mu -/tilt -(fineK mu_num) -(fineK tilt_num) -EFinM lte_fin.
  by rewrite [gamma / _]mulrC.
Qed.

(** Source for [mk2_8_2_q_of]: MK2, Lemma 8.2(q), p. 34, proof on p. 36:
    the first assertion is Codex's [mk2_8_2_q_large_scale]; for the second,
    if z ∈ B ∩ B(0, s) and ρ ∈ (0, 2r) is a bad radius at z, then ρ < 2s,
    since 2|z| ≤ 2s ≤ ρ would make B(z, ρ) good by the first assertion;
    hence ρ < 2 min{s, r}. Direct formalisation. *)
Theorem mk2_8_2_q_of (Q : nat) (M delta gamma r : R) (h : \bar R) (T : G) (p : Hom E Em)
    (q : Hom E Ek) (U : set X) (V : set (Loc U) -> \bar R) :
  mk2_8_2_data Q M delta r h T p q V -> 0 < gamma -> mk2_8_2_centred gamma r T V ->
  mk2_8_2_q_conclusion gamma r h T V.
Proof.
move=> data gamma_pos centred mu variation tilt C.
have [[m2 _ r_pos _ _] _ [_ _ sub_ball _ _] _ _] := data.
have [measure_mu measure_variation measure_tilt finite_ball [c c_pos [mass_c variation_c
  tilt_c]]] := mk2_8_2_centred_fine data centred.
have norm_dist (z : X) : mdist (0 : X) z = N z.
  by rewrite inner_metric_distanceE sub0r inner_normN.
have centred_finite t : 0 < t < 4 * r ->
    (mu (Ball 0%R t) < +oo /\ variation (Ball 0%R t) < +oo /\ tilt (Ball 0%R t) < +oo)%E.
  move=> /andP [_ t_lt]; apply: finite_ball=> y hy; apply: sub_ball.
  exact: le_lt_trans hy t_lt.
have fin_num_of (nu : set X -> \bar R) A : is_measure nu -> (nu A < +oo)%E ->
    nu A \is a fin_num.
  by move=> measure_nu finite_A; rewrite ge0_fin_numE // (measure_nonnegative measure_nu).
have good (z : X) rho : Ball 0 (2 * r) z -> 0 < rho < 2 * r -> 2 * N z <= rho ->
    (variation (Ball z rho) <
      gamma%:E * extended_positive_power (mu (Ball z rho)) exponent)%E /\
    (tilt (Ball z rho) < gamma%:E * mu (Ball z rho))%E.
  move=> hz rho_range two_z.
  have [_ rho_lt] := andP rho_range.
  have sub_z : Ball z rho `<=` U.
    move=> y hy; apply: sub_ball; rewrite /metric_open_ball /=.
    apply: le_lt_trans (metric_triangle (0 : X) z y) _.
    apply: le_lt_trans (lerD hz hy) _.
    by lra.
  have [mu_fin [variation_fin tilt_fin]] := finite_ball z rho sub_z.
  have mu_num := fin_num_of mu _ measure_mu mu_fin.
  have variation_num := fin_num_of variation _ measure_variation variation_fin.
  have tilt_num := fin_num_of tilt _ measure_tilt tilt_fin.
  have [large_v large_t] := mk2_8_2_q_large_scale measure_mu measure_variation measure_tilt
    centred_finite m2 gamma_pos c_pos mass_c variation_c tilt_c hz rho_range
    (eq_ind_r (fun d => 2 * d <= rho) two_z (norm_dist z)).
  split.
    rewrite -(fineK mu_num) -(fineK variation_num) /extended_positive_power -EFinM lte_fin.
    exact: large_v.
  by rewrite -(fineK mu_num) -(fineK tilt_num) -EFinM lte_fin.
split; first exact: good.
move=> s /andP [s_pos s_lt].
have bad_small (z : X) rho : Ball 0 s z -> 0 < rho < 2 * r ->
    ((gamma%:E * extended_positive_power (mu (Ball z rho)) exponent < variation (Ball z rho))%E \/
     (gamma%:E * mu (Ball z rho) < tilt (Ball z rho))%E) -> rho < 2 * Num.min s r.
  move=> zs rho_range bad.
  have [rho_pos rho_lt] := andP rho_range.
  rewrite ltNge; apply/negP=> big.
  have rho_s : 2 * s <= rho.
    have [sr | rs] := leP s r.
      by move: big; rewrite (min_l sr).
    by move: big; rewrite (min_r (ltW rs)) leNgt rho_lt.
  have zN : N z <= s by rewrite -norm_dist.
  have hz : Ball 0 (2 * r) z.
    rewrite /metric_closed_ball /= norm_dist.
    by lra.
  have two_z : 2 * N z <= rho by lra.
  have [good_v good_t] := good z rho hz rho_range two_z.
  by case: bad=> [/(lt_trans good_v) | /(lt_trans good_t)]; rewrite ltxx.
have two_min : 2 * Num.min s r <= 2 * r by rewrite ler_wpM2l // ge_min lexx orbT.
apply/seteqP; split=> z [[Cz [positive bad]] zs]; split=> //; split=> //; split=> //.
  case: bad=> [[rho [rho_range bad]] | [rho [rho_range bad]]]; [left | right]; exists rho.
    by rewrite (andP rho_range).1 (bad_small z rho zs rho_range (or_introl bad)).
  by rewrite (andP rho_range).1 (bad_small z rho zs rho_range (or_intror bad)).
case: bad=> [[rho [/andP [rho_pos rho_lt] bad]] | [rho [/andP [rho_pos rho_lt] bad]]];
  [left | right]; exists rho.
  by rewrite rho_pos (lt_le_trans rho_lt two_min).
by rewrite rho_pos (lt_le_trans rho_lt two_min).
Qed.

(** Source for [mk2_8_2_r_of]: MK2, Lemma 8.2(r), p. 35, proof on p. 36:
    the Besicovitch covering argument is Codex's [mk2_8_2_r_open_domain]
    for the bad set of finite values, which contains B since the closed
    balls B(z, ρ) with z ∈ C(T, 0, r, h) and ρ < 2r lie in U_0. Direct
    formalisation. *)
Theorem mk2_8_2_r_of :
  exists Nb : nat, (0 < Nb)%N /\
  forall (Q : nat) (M delta gamma r : R) (h : \bar R) (T : G) (p : Hom E Em) (q : Hom E Ek)
      (U : set X) (V : set (Loc U) -> \bar R),
    mk2_8_2_data Q M delta r h T p q V -> 0 < gamma <= 1 -> mk2_8_2_centred gamma r T V ->
    mk2_8_2_r_conclusion Nb gamma r h T V.
Proof.
have [Nb [Nb_pos cover]] := @mk2_8_2_r_open_domain R (m + k) m.
exists Nb; split=> //.
move=> Q M delta gamma r h T p q U V data gamma_range centred mu B s s_range.
have [[m2 _ r_pos _ _] _ [open_U sub_U0 sub_ball integral_V bounded_V] _ _] := data.
have [measure_mu measure_variation measure_tilt finite_ball [c c_pos [mass_c variation_c
  tilt_c]]] := mk2_8_2_centred_fine data centred.
have bound := cover U V T (menne_cylinder T 0 r h) r s gamma c m2 r_pos s_range gamma_range
  c_pos open_U sub_ball integral_V.1 bounded_V mass_c variation_c tilt_c.
apply: le_trans bound.
apply: (measure_mono measure_mu)=> z [hB hz]; split=> //.
apply: (mk2_8_2_bad_set_fine _ (measure_nonnegative measure_mu)
  (measure_nonnegative measure_variation) (measure_nonnegative measure_tilt) hB).
move=> w rho hw /andP [_ hrho].
exact: finite_ball w rho (subset_trans (mk2_8_2_ball_U0 hw hrho) sub_U0).
Qed.

(** Source for [mk2_8_2_u_of]: MK2, Lemma 8.2(u), p. 35, proof on
    pp. 38–39: (a) is Codex's [mk2_8_2_u_a], (b) is [mk2_8_2_u_b] and (c)
    is [mk2_8_2_u_c], applied with n = m + k and with the maps p^* and q^*
    of 8.2(ii); B is contained in the bad set of finite values used there.
    Direct formalisation. *)
Theorem mk2_8_2_u_of :
  exists Gamma_u : R -> R,
  forall (Q : nat) (M delta gamma r : R) (h : \bar R) (T : G) (p : Hom E Em) (q : Hom E Ek)
      (U : set X) (V : set (Loc U) -> \bar R),
    mk2_8_2_data Q M delta r h T p q V -> 0 < gamma <= 1 -> mk2_8_2_centred gamma r T V ->
    mk2_8_2_u_conclusion (Gamma_u gamma) gamma r h T p q V.
Proof.
have u_a := @mk2_8_2_u_a R (m + k) m.
have u_b := @mk2_8_2_u_b R (m + k) m.
have [families [families_pos u_c]] := @mk2_8_2_u_c R (m + k) m.
rewrite /mk2_adapted_projections addKn in u_a u_b u_c.
exists (fun gamma => 16 * m%:R * families%:R / gamma ^+ 2).
move=> Q M delta gamma r h T p q U V data gamma_range centred Mv mu variation C B.
have [gamma_pos gamma_le1] := andP gamma_range.
have [[m2 _ r_pos _ _] projections [open_U sub_U0 sub_ball integral_V bounded_V] _ _] := data.
have [measure_mu measure_variation measure_tilt finite_ball [c c_pos [mass_c variation_c
  tilt_c]]] := mk2_8_2_centred_fine data centred.
have finite_C (z : X) rho : menne_cylinder T 0 r h z -> 0 < rho < 2 * r ->
    (mu (Ball z rho) < +oo /\ variation (Ball z rho) < +oo /\
      menne_local_tilt T V (Ball z rho) < +oo)%E.
  move=> hz /andP [_ hrho].
  exact: finite_ball z rho (subset_trans (mk2_8_2_ball_U0 hz hrho) sub_U0).
have B_fine : B `<=`
    menne_approximation_bad_set mu variation (menne_local_tilt T V) m C r gamma.
  exact: (mk2_8_2_bad_set_fine finite_C (measure_nonnegative measure_mu)
    (measure_nonnegative measure_variation) (measure_nonnegative measure_tilt)).
split.
  have m1 : (2 : R) <= m%:R by rewrite (ler_nat R 2 m).
  have f1 : (1 : R) <= families%:R by rewrite ler1n.
  have g2 : gamma ^+ 2 <= 1 by rewrite expr_le1 // ltW.
  rewrite ler_pdivlMr ?exprn_gt0 // mul1r.
  by nra.
move=> s W u j l s_range W8 class_u lip_u adj_j adj_l.
have [j0 [l0 [[orth_j0 adj_j0] [orth_l0 adj_l0] fixed_j0 kernel_l0]]] := projections.
have -> : j = j0.
  apply: hom_ext=> x; rewrite -!hom_as_linearE.
  exact: (adjoint_unique hP (adjoint_reverse hPm hP adj_j) (adjoint_reverse hPm hP adj_j0) x).
have -> : l = l0.
  apply: hom_ext=> x; rewrite -!hom_as_linearE.
  exact: (adjoint_unique hP (adjoint_reverse hPk hP adj_l) (adjoint_reverse hPk hP adj_l0) x).
move=> w Sigma tangent C8.
have adapted := And4 (conj orth_j0 adj_j0) (conj orth_l0 adj_l0) fixed_j0 kernel_l0.
have m_pos : (0 < m)%N by apply: leq_trans m2.
split.
- exact: (u_a T p q j0 l0 W u gamma m_pos gamma_pos adapted class_u lip_u).
- move=> z [hB hz].
  exact: (u_b U V T C r s gamma c p q j0 l0 W u m2 r_pos s_range gamma_pos c_pos open_U
    sub_ball integral_V.1 adapted W8 class_u lip_u bounded_V mass_c variation_c tilt_c z
    (conj (B_fine z hB) hz)).
- have [_ bound] := u_c U V T C r s gamma c p q j0 l0 W u m2 r_pos s_range gamma_range c_pos
    open_U sub_ball integral_V.1 adapted W8 class_u lip_u bounded_V mass_c variation_c tilt_c.
  apply: le_trans bound; apply: (measure_mono measure_mu)=> z [hB hz]; split=> //.
  exact: B_fine.
Qed.

(** Source for [mk2_8_2_statement]: MK2, Lemma 8.2, pp. 33–35, proofs on
    pp. 35–39: for m, n, Q, L, M and δ as in the lemma "there exists
    0 < ε < ∞" such that, under (i)–(xvi), "Lip f ≤ L and the following
    hold": (q), (r), (s), (t) and (u). Here n = m + k; β(n) is Nb; the
    numbers Γ of (t) and (u)(c) are the functions [Gamma_t] of Q, L and γ
    and [Gamma_u] of γ. *)
Definition mk2_8_2_statement : Prop :=
  exists (Nb : nat) (Gamma_t : nat -> R -> R -> R) (Gamma_u : R -> R), (0 < Nb)%N /\
  forall (Q : nat) (L M delta : R), (0 < Q)%N -> 0 < L -> 1 <= M -> 0 < delta < 1 / 2 ->
  exists epsilon : R, 0 < epsilon <= 1 /\
  forall (gamma r : R) (h : \bar R) (T : G) (p : Hom E Em) (q : Hom E Ek) (U : set X)
      (V : set (Loc U) -> \bar R) (f : Em -> QQ Q) (g : Em -> Ek),
    0 < gamma <= epsilon -> mk2_8_2_data Q M delta r h T p q V ->
    mk2_8_2_centred gamma r T V -> mk2_8_2_height T V ->
    let C := menne_cylinder T 0 r h in
    let mu := local_varifold_weight V in
    let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
      (menne_local_tilt T V) C r gamma in
    let A := C `\` B in
    let X0 := mk2_8_2_X mu p A Q in
    mk2_8_2_f_requirement mu p q A f -> mk2_8_2_g_requirement X0 f g ->
    menne2012_lipschitz_bound X0 f L /\ [/\ mk2_8_2_q_conclusion gamma r h T V,
      mk2_8_2_r_conclusion Nb gamma r h T V,
      mk2_8_2_s_conclusion Nb L delta gamma r h T p V f,
      mk2_8_2_t_conclusion (Gamma_t Q L gamma) L delta gamma r h T p V f g &
      mk2_8_2_u_conclusion (Gamma_u gamma) gamma r h T p q V].

Theorem mk2_8_2_of : menne2012_5_7_statement R -> mk2_8_2_statement.
Proof.
move=> statement.
have [Nb [Nb_pos r_of]] := mk2_8_2_r_of.
have [Nt [Nt_pos t_of]] := @mk2_8_2_t_of R m k statement.
have [Gamma_u u_of] := mk2_8_2_u_of.
pose ct (Q : nat) (L gamma : R) := m%:R * Q%:R * (1 + L ^+ 2) +
  m%:R * L ^+ 2 * (4 * m%:R * Nt%:R / gamma ^+ 2 * menne2012_gamma7 R m Q).
exists Nb, (fun Q L gamma => 1 + ct Q L gamma), Gamma_u; split=> //.
move=> Q L M delta Q_pos L_pos M_ge1 delta_range.
have [eps_t [eps_t_range t_core]] := t_of Q L M delta Q_pos L_pos M_ge1 delta_range.
have [delta_pos delta_half] := andP delta_range.
have delta_le1 : delta <= 1.
  by apply: le_trans (ltW delta_half) _; rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
case: (posnP (m + k)%N)=> [n_zero | n_pos].
  exists 1; split; first by rewrite ltr01 lexx.
  move=> gamma r h T p q U V f g _ [[m2 _ _ _ _] _ _ _ _].
  exfalso; move: m2; apply/negP; rewrite -ltnNge.
  by apply: leq_ltn_trans (leq_addr k m) _; rewrite n_zero.
have delta_range' : 0 < delta <= 1 by rewrite delta_pos delta_le1.
have [eps_c eps_c_le1 menne_epsilon] :=
  mk2_8_2_epsilon_choice statement n_pos Q_pos L_pos M_ge1 delta_range'.
have [eps_t_pos eps_t_le1] := andP eps_t_range.
exists (Num.min eps_t eps_c); split.
  by rewrite lt_min eps_t_pos menne_epsilon.1 /= ge_min eps_t_le1.
move=> gamma r h T p q U V f g gamma_range data centred height C mu B A X0
  requirement g_requirement.
have [gamma_pos gamma_le] := andP gamma_range.
have gamma_t : 0 < gamma <= eps_t.
  by rewrite gamma_pos (le_trans gamma_le) // ge_min lexx.
have gamma_c : 0 < gamma <= eps_c.
  by rewrite gamma_pos (le_trans gamma_le) // ge_min lexx orbT.
have gamma_one : 0 < gamma <= 1.
  by rewrite gamma_pos (le_trans gamma_le) // ge_min eps_t_le1.
have [[m2 _ r_pos _ _] _ [_ _ _ integral_V _] _ _] := data.
have measure_mu : is_measure mu := mk2_8_2_weight_measure integral_V.1.
have r_concl := r_of Q M delta gamma r h T p q U V data gamma_one centred.
split.
  have lipschitz := mk2_8_2_lipschitz_core Q_pos menne_epsilon data gamma_c requirement.
  exact: lipschitz.
split.
- exact: mk2_8_2_q_of data gamma_pos centred.
- exact: r_concl.
- move=> hypotheses s s_range; split.
    have first := mk2_8_2_s_first_core Q_pos L_pos delta_pos menne_epsilon data gamma_c
      requirement hypotheses s_range.
    exact: first.
  have [s_pos s_le] := andP s_range.
  have s2_range : 0 < 2 * s < 2 * r.
    rewrite mulr_gt0 //= ltr_pM2l //; apply: le_lt_trans s_le _.
    by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
  have bound : (mu (B `&` menne_cylinder T 0%R s (delta * s)%:E) <=
      (4 * m%:R * Nb%:R / gamma ^+ 2)%:E * mk2_8_2_Xi T V (2 * s))%E.
    apply: le_trans (r_concl (2 * s) s2_range).
    apply: (measure_mono measure_mu)=> z [hB hCs]; split=> //.
    apply: (mk2_8_2_s_cylinder_in_ball delta_le1 (ltW s_pos)).
    have [hzT hzN] := hCs; split; first exact: hzT.
    by rewrite (linB (hom_eval_linear _)) hom_of_linearE -lee_fin.
  rewrite [4 * _ * _ / _ * _]mulrC [(_ * (4 * _ * _ / _))%:E]EFinM -muleA.
  apply: lee_wpmul2l; last exact: bound.
  by rewrite lee_fin mk2_8_2_gamma7_nonnegative.
- have g7 : 0 <= menne2012_gamma7 R m Q := mk2_8_2_gamma7_nonnegative R m Q.
  have ct_ge0 : 0 <= ct Q L gamma.
    have inv_ge0 : 0 <= (gamma ^+ 2)^-1 by rewrite invr_ge0 exprn_ge0 // ltW.
    have m0 : (0 : R) <= m%:R := ler0n R m.
    have Q0 : (0 : R) <= Q%:R := ler0n R Q.
    have N0 : (0 : R) <= Nt%:R := ler0n R Nt.
    have four : (0 : R) <= 4 by lra.
    rewrite /ct; apply: addr_ge0.
      by apply: mulr_ge0; [exact: mulr_ge0 | rewrite addr_ge0 ?sqr_ge0].
    apply: mulr_ge0; first exact: mulr_ge0 m0 (sqr_ge0 L).
    apply: mulr_ge0 g7; apply: mulr_ge0 inv_ge0; apply: mulr_ge0 N0.
    exact: mulr_ge0 four m0.
  split; first by rewrite lerDl.
  move=> hypotheses s s_range.
  apply: le_trans (t_core gamma r h T p q U V f g gamma_t data centred height requirement
    g_requirement hypotheses s s_range) _.
  have Xi0 := mk2_8_2_Xi_nonnegative T (2 * s) integral_V.1.
  have key : ct Q L gamma <= (1 + ct Q L gamma) ^+ 2 by rewrite expr2; nra.
  rewrite -lee_fin in key.
  exact: (lee_wpmul2r Xi0 key).
- exact: u_of Q M delta gamma r h T p q U V data gamma_one centred.
Qed.

Theorem mk2_8_2 : mk2_8_2_statement.
Proof. exact: mk2_8_2_of (@menne2012_5_7 R). Qed.

End Lemma82.
