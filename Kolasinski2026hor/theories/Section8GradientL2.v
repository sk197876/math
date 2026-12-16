(** MK2, Lemma 8.2(t), p. 35, proof on p. 38: under the hypotheses of
    8.2 and the additional hypotheses of (s),
      ‖Dg‖^2_{L^2(B(0, s))} ≤ Γ^2 Ξ(2s)  for 0 < s ≤ r/2,
    with Γ^2 = m Q (1 + L^2) + Δ and Δ = 4 m^2 Γ_(7) L^2 β(n) γ^{−2}.

    The proof follows MK2: ‖Dg‖^2_{L^2(B(0, s))} is split into the parts
    over X ∩ B(0, s) and B(0, s) ∖ X. The first part is bounded by
    m Q (1 + L^2) Ξ(s) (eq:bad:gradient-good-bound) from the pointwise
    estimate of Section8GradientPointwise.v, Rademacher's theorem
    (Federer 3.1.6), |Dg|^2 ≤ m ‖Dg‖^2 (Allard 2.2), the area-formula step
    [mk2_area_tilt_inequality] and the inclusion of the relevant part of
    spt ‖V‖ in C(T, 0, 3s, 3s) ([mk2_8_2_gradient_region]); the second
    part is K2's [mk2_8_2_t_holes_of]. The theorem is conditional on the
    exact statement of Menne (2012), Lemma 5.7, and on the area-formula
    step [mk2_area_tilt_inequality] (see Section8GradientArea.v).

    Representation. The function g of 8.2(xi) is a map R^m → R^{n−m} with
    g = η_Q ∘ f on X such that every Lipschitz constant of η_Q ∘ f on X is
    one of g on R^m; this expresses Lip g = Lip(η_Q ∘ f)
    ([mk2_8_2_g_requirement]). Dg(x) is the differential of g at x where
    it exists (Federer 3.1.1) and 0 elsewhere ([mk2_8_2_gradient]), and
    ‖Dg‖^2_{L^2(S)} is the upper integral ∫^*_S |Dg|^2 dL^m (Federer
    2.4.10) with the Hilbert–Schmidt norm |·| ([hom_norm]). β(n) is the
    number Nb of [mk2_8_2_s_of], ε is chosen as in [mk2_8_2_s_of] and
    [mk2_8_2_t_holes_of], and Γ^2 is written
    m Q (1 + L^2) + m L^2 (4 m Nb γ^{−2} Γ_(7)).

    Divergences. The bound over X ∩ B(0, s) is proved with the smaller
    factor m (1 + L^2) (divergence (b) of Section8GradientPointwise.v);
    the inequality of the statement follows since Q ≥ 1. The integral
    over (A ∩ p^{-1}[X ∩ B(0, s)]) × G(n, m) in eq:bad:gradient-good is
    replaced by that over B(0, 2s) × G(n, m) for V⌞(U_0 × G(n, m)), which
    lies in C(T, 0, 3s, 3s) × G(n, m); the fibre points of X ∩ B(0, s)
    lie in B(0, 2s) by (xvi). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities Hom HomInner HomSpaceTopology Bilinear
  MetricClosedBalls MeasureUP MeasureBasic MeasureSplit MeasureSupport MeasureSupportLaws
  MeasurePushforward MeasureDensity ContinuousRadonDensity ExtendedPositivePower AdjointUP
  OrthogonalMaps MetricSubsetBackground PartialFunctionUP MetricDensities
  EuclideanLebesgueDimensions MeasureAlmostUP MeasureAlmostBasic EuclideanHomOperator
  NormDifferentialUP NormDifferentialDirectional NormedCurveDerivativeUP Rademacher
  LipschitzUP HilbertFormCompactness SummableRealFunctionUP EuclideanClosedBallCompact
  PositiveRadiusLimits ExtendedRealBounds RealMetricBackground.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardVarifolds
  AllardLocalVarifolds AllardLocalFirstVariation AllardProjectionGapDecomposition
  AllardCompactnessStatement AllardHomInnerProduct AllardRectifiableVarifolds
  AllardLocalVarifoldOpenRestriction.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements
  ApproximationStatement.
From Menne2012 Require Import MultiplePointAverage Lemma57Statement Lemma57Part3.
From MK2 Require Import HeightCylinderGeometry Section8TiltMeasures Section8LemmaSetting
  Section8LipschitzBound Section8HoleEstimate Section8GradientBound Section8GradientPointwise
  Section8GradientArea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientL2.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation Em := (R_n R m).
Local Notation Ek := (R_n R k).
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
Local Notation ON := (@euclidean_operator_norm R (m + k) (m + k)).
Local Notation OW := (@euclidean_operator_norm R m k).
Local Notation HS := (hom_norm hPm hPk (@coordinate_basisP R m)).
Local Notation eta := (@menne_multiple_point_average R k _).

(** Source for [mk2_8_2_g_requirement]: MK2, Lemma 8.2(xi), p. 34:
    g : R^m → R^{n−m} is a Lipschitz extension of η_Q ∘ f : X → R^{n−m}
    with Lip g = Lip(η_Q ∘ f); here every Lipschitz constant of η_Q ∘ f
    on X is one of g. Definition. *)
Definition mk2_8_2_g_requirement (Q : nat) (X0 : set Xm) (f : Em -> QQ Q) (g : Em -> Ek) :
    Prop :=
  (forall y, X0 y -> g y = eta (f y)) /\
  forall c, 0 <= c ->
    (forall y z, X0 y -> X0 z -> Nk (eta (f y) - eta (f z)) <= c * Nm (y - z)) ->
    forall y z, Nk (g y - g z) <= c * Nm (y - z).

(** Source for [mk2_8_2_gradient]: MK2, Lemma 8.2(t), p. 35, and
    Federer 3.1.1, p. 209: Dg(x) is the differential of g at x where g is
    differentiable, and 0 elsewhere (a set of measure zero by 3.1.6).
    Definition. *)
Definition mk2_8_2_gradient (g : Em -> Ek) (x : Em) : Hom Em Ek :=
  if pselect (norm_differentiable_at Nm Nk setT g x) is left h then proj1_sig (cid h)
  else 0.

(** Source for [mk2_8_2_energy_density]: MK2, Lemma 8.2(t), p. 35:
    |Dg(x)|^2 with the Hilbert–Schmidt norm, the integrand of
    ‖Dg‖^2_{L^2}. Definition. *)
Definition mk2_8_2_energy_density (g : Em -> Ek) (x : Em) : R := HS (mk2_8_2_gradient g x) ^+ 2.

(** Source for [mk2_8_2_gradientE]: Federer 3.1.1, p. 209: the
    differential is unique. Supporting lemma. *)
Lemma mk2_8_2_gradientE (g : Em -> Ek) (x : Em) (D : Hom Em Ek) :
  has_norm_differential Nm Nk setT g x D -> mk2_8_2_gradient g x = D.
Proof.
move=> differential; rewrite /mk2_8_2_gradient.
case: pselect=> [h|none]; last by exfalso; apply: none; exists D.
exact: (norm_differential_unique (inner_norm_real_norm hPm) (inner_norm_real_norm hPk)
  (proj2_sig (cid h)) differential).
Qed.

(** Source for [mk2_differential_lipschitz]: Federer 3.1.1, p. 209, and
    2.2.7, p. 64: if g has Lipschitz constant c, then ‖Dg(x)‖ ≤ c at
    every point of differentiability. Supporting lemma. *)
Lemma mk2_differential_lipschitz (g : Em -> Ek) (x : Em) (D : Hom Em Ek) (c : R) :
  has_norm_differential Nm Nk setT g x D -> 0 <= c ->
  (forall y z, Nk (g y - g z) <= c * Nm (y - z)) -> OW D <= c.
Proof.
move=> differential c0 lipschitz.
apply: hom_operator_norm_least; first exact: c0.
move=> v; apply/ler_addgt0Pr=> e e0.
have [d [d0 close]] := norm_differential_directional_limit (inner_norm_real_norm hPm)
  (inner_norm_real_norm hPk) differential v e0.
have t0 : 0 < d / 2 by rewrite divr_gt0.
have td : 0 < `|d / 2| < d.
  by rewrite gtr0_norm // t0 /= ltr_pdivrMr // ltr_pMr // ltr1n.
have near := close _ td.
set u := (d / 2)^-1 *: (g (x + d / 2 *: v) - g x) in near.
have u_bound : Nk u <= c * Nm v.
  rewrite /u inner_normZ normfV (gtr0_norm t0).
  have := lipschitz (x + d / 2 *: v) x.
  rewrite addrAC subrr add0r inner_normZ (gtr0_norm t0) => bound.
  by rewrite ler_pdivrMl // mulrCA.
have triangle := inner_norm_triangle hPk u (D v - u).
rewrite addrC subrK in triangle.
apply: le_trans triangle _; apply: lerD=> //.
by rewrite -inner_normN opprB ltW.
Qed.

(** Source for [mk2_8_2_gradient_bound]: MK2, proof of Lemma 8.2(t),
    p. 38: "|Dg(x)|^2 ≤ m L^2 for L^m almost all x", here at every x, if
    g has Lipschitz constant L; Allard 2.2: |Dg(x)| ≤ m^{1/2} ‖Dg(x)‖.
    Supporting lemma. *)
Lemma mk2_8_2_gradient_bound (g : Em -> Ek) (L : R) (x : Em) :
  0 <= L -> (forall y z, Nk (g y - g z) <= L * Nm (y - z)) ->
  0 <= mk2_8_2_energy_density g x <= m%:R * L ^+ 2.
Proof.
move=> L0 lipschitz; rewrite /mk2_8_2_energy_density sqr_ge0 /=.
rewrite /mk2_8_2_gradient; case: pselect=> [h|_]; last first.
  by rewrite /hom_norm inner_norm0 expr0n /= mulr_ge0 ?ler0n ?sqr_ge0.
set D := proj1_sig (cid h).
have DL := mk2_differential_lipschitz (proj2_sig (cid h)) L0 lipschitz.
have [_ upper] := allard_2_2_norm_comparison hPm hPk (@coordinate_basisP R m) D.
have HS0 : 0 <= HS D := inner_norm_nonnegative _ _.
have OW0 : 0 <= OW D := hom_operator_norm_nonnegative _ _ _ _.
have sm0 : 0 <= Num.sqrt (m%:R : R) := sqrtr_ge0 _.
have : HS D <= Num.sqrt m%:R * L.
  by apply: le_trans upper _; exact: ler_wpM2l.
move=> bound; have := lerXn2r 2 HS0 (mulr_ge0 sm0 L0) bound.
by rewrite exprMn sqr_sqrtr ?ler0n.
Qed.

(** Source for [mk2_8_2_g_lipschitz]: MK2, proof of Lemma 8.2(t), p. 38:
    "Lip g ≤ Lip f ≤ L", by 8.2(xi) and Menne (2012), 2.4: |η_Q(a) − η_Q(b)|
    ≤ Q^{−1/2} G(a, b). Supporting lemma. *)
Lemma mk2_8_2_g_lipschitz (Q : nat) (X0 : set Xm) (f : Em -> QQ Q) (g : Em -> Ek) (L : R) :
  (0 < Q)%N -> 0 <= L -> mk2_8_2_g_requirement X0 f g -> menne2012_lipschitz_bound X0 f L ->
  forall y z, Nk (g y - g z) <= L * Nm (y - z).
Proof.
move=> Q0 L0 [_ extension] lipschitz.
apply: extension L0 _ => y z hy hz.
apply: le_trans (menne_multiple_point_average_lipschitz Q0 (f y) (f z)) _.
have bound : menne_matching_distance (f y) (f z) <= L * Nm (y - z).
  by rewrite -inner_metric_distanceE; exact: lipschitz.
have G0 : 0 <= menne_matching_distance (f y) (f z) := mdist_ge0 (f y) (f z).
have sQ : 1 <= Num.sqrt (Q%:R : R).
  have Q1 : (1 : R) <= Q%:R by rewrite ler1n.
  by have := ler_wsqrtr Q1; rewrite sqrtr1.
have inv1 : (Num.sqrt (Q%:R : R))^-1 <= 1 by rewrite invf_le1 // (lt_le_trans ltr01 sQ).
apply: le_trans bound; apply: le_trans (ler_wpM2r G0 inv1) _.
by rewrite mul1r.
Qed.

(** Source for [mk2_8_2_Xi_nonnegative]: MK2, Lemma 8.2(xv), p. 34:
    Ξ(s) ≥ 0. Supporting lemma. *)
Lemma mk2_8_2_Xi_nonnegative (T : G) (U : set X) (V : set (Loc U) -> \bar R) (s : R) :
  @allard_local_varifold R (m + k) m U V -> (0 <= mk2_8_2_Xi T V s)%E.
Proof.
move=> is_V.
pose Mv := @allard_local_to_ambient R (m + k) m U V.
have measure_M : is_measure Mv.
  exact: (measure_pushforward_is_measure set_val is_V.1).
have measure_squared : is_measure (mk2_squared_tilt T Mv).
  apply: (@measure_pushforward_is_measure R GB X pi).
  exact: (@measure_with_density_is_measure R GB Mv measure_M _
    (@continuous_radon_density_nonnegative R GB Mv measure_M (mk2_squared_tilt_weight T)
      (fun z => sqr_ge0 _))).
rewrite /mk2_8_2_Xi; apply: adde_ge0; first exact: extended_positive_power_nonnegative.
exact: (measure_nonnegative measure_squared).
Qed.

Section GoodCore.
Variables (Q : nat) (L M delta epsilon : R).
Hypotheses (Q_pos : (0 < Q)%N) (L_pos : 0 < L)
  (menne_epsilon : mk2_8_2_menne_epsilon m k Q L M delta epsilon).

(** Source for [mk2_8_2_gradient_good_core]: MK2, proof of Lemma 8.2(t),
    p. 38, eq:bad:gradient-good-bound: ‖Dg‖^2_{L^2(X ∩ B(0, s))} ≤
    m Q (1 + L^2) Ξ(s), here with the factor m (1 + L^2), for 0 < s ≤ r/2;
    from the pointwise estimate [mk2_8_2_gradient_pointwise] for
    V' = V⌞(U_0 × G(n, m)), Rademacher's theorem (Federer 3.1.6), Allard
    2.2, the area-formula step [mk2_area_tilt_inequality] with
    K = B(0, 2s) and eq:bad:gradient-region. Proof step. *)
Theorem mk2_8_2_gradient_good_core (gamma r : R) (h : \bar R) (T : G) (p : Hom E Em)
    (q : Hom E Ek) (U : set X) (V : set (Loc U) -> \bar R) (f : Em -> QQ Q) (g : Em -> Ek) :
  mk2_area_tilt_inequality T p ->
  mk2_8_2_data Q M delta r h T p q V -> 0 < gamma <= epsilon -> mk2_8_2_height T V ->
  let C := menne_cylinder T 0 r h in
  let mu := local_varifold_weight V in
  let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
    (menne_local_tilt T V) C r gamma in
  let A := C `\` B in
  let X0 := mk2_8_2_X mu p A Q in
  mk2_8_2_f_requirement mu p q A f -> mk2_8_2_g_requirement X0 f g ->
  forall s, 0 < s <= r / 2 ->
    (measure_with_density Leb (real_total_integrand (mk2_8_2_energy_density g))
        (metric_closed_ball (0%R : Xm) s `&` X0) <=
      (m%:R * (1 + L ^+ 2))%:E * mk2_8_2_Xi T V s)%E.
Proof.
move=> area data gamma_range height C mu B A X0 requirement g_requirement s
  /andP [s_pos s_r].
have [[m2 _ r_pos h_pos _] projections [open_U sub_U0 _ integral_V _] _ _] := data.
have is_V := integral_V.1.
have m0 : (0 < m)%N by apply: leq_trans m2.
have L0 : 0 <= L := ltW L_pos.
have measure_Leb := euclidean_lebesgue_is_measure R m.
have measure_mu : is_measure mu := mk2_8_2_weight_measure is_V.
pose U0 := mk2_8_2_U0 T r h.
pose V' := @allard_local_open_restrict R (m + k) m U U0 V.
have open_U0 : open U0 := mk2_8_2_U0_open T r h.
have [conclusion bad_eq X1_eq weight_eq density_eq] :=
  mk2_8_2_menne_conclusion Q_pos menne_epsilon data gamma_range requirement.
have [_ _ _ upper_eq _] := mk2_8_2_restriction_agreement sub_U0 is_V.
have sub_C : C `<=` U0 by exact: mk2_8_2_cylinder_U0.
have sub_A : A `<=` C by move=> z [].
have [X_eq requirement_eq] := @mk2_8_2_X_congr R m k (local_varifold_weight V') mu p q A Q f
  (fun z hz => upper_eq z (sub_C z (sub_A z hz)))
  (fun z c hz => density_eq z c (sub_C z (sub_A z hz))).
have requirement' := proj2 requirement_eq requirement.
have lipschitz0 := mk2_8_2_lipschitz_core Q_pos menne_epsilon data gamma_range requirement.
have lipschitz : menne2012_lipschitz_bound (mk2_8_2_X (local_varifold_weight V') p A Q) f L.
  by rewrite X_eq.
have tangent : menne2012_tangent_property (local_varifold_weight V') p q
    (mk2_8_2_X (local_varifold_weight V') p A Q) f.
  rewrite X_eq; move: conclusion=> [_ [_ [_ [_ [tangent _]]]]].
  by move: tangent; rewrite /= bad_eq -/A X1_eq.
have average y : mk2_8_2_X (local_varifold_weight V') p A Q y -> g y = eta (f y).
  by rewrite X_eq; exact: g_requirement.1.
have pointwise := mk2_8_2_gradient_pointwise m0 Q_pos L0 projections requirement' lipschitz
  tangent average.
rewrite X_eq in pointwise.
have g_L := mk2_8_2_g_lipschitz Q_pos L0 g_requirement lipschitz0.
have rademacher : measure_almost_everywhere Leb
    [set y | norm_differentiable_at Nm Nk setT g y].
  apply: federer_3_1_6; exists L; split=> //; split=> // y z _ _.
  by rewrite !inner_metric_distanceE; exact: g_L.
pose K := metric_closed_ball (0 : X) (2 * s).
have compact_K : compact K := @euclidean_closed_metric_ball_compact R (m + k) 0 (2 * s).
have zero_C : C 0.
  rewrite /C /menne_cylinder /= subrr -[(set_val T : Hom E E) 0]hom_as_linearE linear0.
  rewrite subrr inner_norm0; split; first exact: ltW r_pos.
  exact: ltW h_pos.
have K_U0 : K `<=` U0.
  apply: (mk2_8_2_ball_U0 zero_C).
  by rewrite ltr_pM2l //; apply: le_lt_trans s_r _; rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
have K_cylinder : K `<=` menne_cylinder T 0 (3 * s) (3 * s)%:E.
  move=> z Kz.
  have Nz : N z <= 2 * s.
    by move: Kz; rewrite /K /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
  have [normT normperp] := mk2_8_2_projections_norms projections z.
  have [pythagoras _] := mk2_8_2_pythagoras z projections.
  rewrite /menne_cylinder /= subr0 lee_fin normT normperp.
  have a0 := inner_norm_nonnegative hPm (p z).
  have b0 := inner_norm_nonnegative hPk (q z).
  have c0 := inner_norm_nonnegative hP z.
  move: pythagoras Nz a0 b0 c0.
  set a := Nm (p z); set b := Nk (q z); set c := N z.
  move=> pythagoras Nz a0 b0 c0.
  by split; nra.
pose c := m%:R * (1 + L ^+ 2).
have c0 : 0 <= c by rewrite mulr_ge0 ?ler0n // addr_ge0 ?ler01 ?sqr_ge0.
have integral_V' : @is_local_integral_varifold R (m + k) m U0 V'.
  exact: (allard_local_open_restrict_integral sub_U0 open_U0 integral_V).
have ae : measure_almost_everywhere_on Leb (metric_closed_ball (0 : Xm) s `&` X0)
    [set y | exists (z : X) (S : G), [/\ K z, p z = y,
      exists2 j : nat, (0 < j)%N &
        partial_function_graph (metric_density m (local_varifold_weight V')) z (j%:R)%:E,
      partial_function_graph (@approximate_tangent_plane R (m + k) m
        (local_varifold_weight V')) z S &
      mk2_8_2_energy_density g y <= c * ON ((set_val S : Hom E E) - set_val T) ^+ 2]].
  apply/(measure_almost_everywhere_on_implication _ _ _).2.
  apply: (measure_almost_everywhere_mono measure_Leb _ (measure_almost_everywhere_and
    measure_Leb ((measure_almost_everywhere_on_implication _ _ _).1 pointwise) rademacher)).
  move=> y [at_y [D differential]] [ball_y X0y].
  have [z [S [fibre_z density_z tangent_z bound]]] := at_y X0y D differential.
  exists z, S; split=> //; first last.
  - rewrite /mk2_8_2_energy_density (mk2_8_2_gradientE differential).
    have [_ upper] := allard_2_2_norm_comparison hPm hPk (@coordinate_basisP R m) D.
    have HS0 : 0 <= HS D := inner_norm_nonnegative _ _.
    have OW0 : 0 <= OW D := hom_operator_norm_nonnegative _ _ _ _.
    have sm0 : 0 <= Num.sqrt (m%:R : R) := sqrtr_ge0 _.
    have := lerXn2r 2 HS0 (mulr_ge0 sm0 OW0) upper.
    rewrite exprMn sqr_sqrtr ?ler0n // => HS_bound.
    apply: le_trans HS_bound _; rewrite /c -mulrA.
    by apply: ler_wpM2l bound; rewrite ler0n.
  - exact: fibre_z.2.
  have [j j_pos density_j] := density_z.
  have U0z : U0 z := sub_C z (sub_A z fibre_z.1).
  have density_mu := (density_eq z _ U0z).1 density_j.
  have support : measure_support mu z.
    apply: (@menne2012_upper_density_support _ _ m) measure_mu _.
    have [upper _] := (metric_density_graph _ _ _ _).1 density_mu.
    by rewrite upper lte_fin ltr0n.
  have ball_z : ((fun w : X => (p w : Xm)) @^-1` metric_closed_ball (0 : Xm) s) z.
    by rewrite /= fibre_z.2.
  have cylinder_z := @mk2_8_2_gradient_region R m k T p q U V s projections height z
    (conj support ball_z).
  move: cylinder_z; rewrite /menne_cylinder /= subr0 lee_fin=> -[Tz perp_z].
  rewrite /K /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
  have := inner_norm_triangle hP ((set_val T : Hom E E) z) (z - (set_val T : Hom E E) z).
  rewrite addrC subrK=> triangle.
  apply: le_trans triangle _.
  by rewrite mulr2n mulrDl mul1r lerD.
have grad0 y : 0 <= mk2_8_2_energy_density g y := sqr_ge0 _.
have area_bound := area U0 V' K _ _ c open_U0 integral_V' compact_K K_U0 c0 grad0 ae.
apply: le_trans area_bound _.
apply: lee_wpmul2l; first by rewrite lee_fin.
have agree : mk2_squared_tilt T (@allard_local_to_ambient R (m + k) m U0 V') K =
    mk2_squared_tilt T (@allard_local_to_ambient R (m + k) m U V) K.
  rewrite /mk2_squared_tilt /measure_pushforward.
  apply: (allard_local_open_restrict_with_density open_U0 _ is_V).
  by move=> w hw; exact: K_U0.
rewrite agree.
pose Mv := @allard_local_to_ambient R (m + k) m U V.
have measure_M : is_measure Mv.
  exact: (measure_pushforward_is_measure set_val is_V.1).
have measure_squared : is_measure (mk2_squared_tilt T Mv).
  apply: (@measure_pushforward_is_measure R GB X pi).
  exact: (@measure_with_density_is_measure R GB Mv measure_M _
    (@continuous_radon_density_nonnegative R GB Mv measure_M (mk2_squared_tilt_weight T)
      (fun z => sqr_ge0 _))).
apply: le_trans (measure_mono measure_squared K_cylinder) _.
rewrite /mk2_8_2_Xi; apply: leeDr.
exact: extended_positive_power_nonnegative.
Qed.

End GoodCore.

(** Source for [mk2_8_2_t_of_area]: MK2, Lemma 8.2(t), p. 35, proof on
    p. 38: "There exists 1 ≤ Γ < ∞ determined by Q, m, n, L and γ such
    that, under the additional hypotheses of (s), for s ∈ (0, r/2] there
    holds ‖Dg‖^2_{2;0,s} ≤ Γ^2 Ξ(2s)", with "Γ^2 = m Q (1 + L^2) + Δ" and
    Δ = 4 m^2 Γ_(7) L^2 β(n) γ^{−2}, written m L^2 (4 m Nb γ^{−2} Γ_(7)).
    ε is that of (s) and (t); (xvi) is [mk2_8_2_height]. Direct
    formalisation (conditional on 5.7 and on the area-formula step
    [mk2_area_tilt_inequality]). *)
Theorem mk2_8_2_t_of_area :
  menne2012_5_7_statement R ->
  (forall (T : G) (p : Hom E Em) (q : Hom E Ek),
    mk2_8_2_projections T p q -> mk2_area_tilt_inequality T p) ->
  exists Nb : nat, (0 < Nb)%N /\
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
    mk2_8_2_s_hypotheses L delta r T mu X0 f ->
    forall s, 0 < s <= r / 2 ->
      (measure_with_density Leb (real_total_integrand (mk2_8_2_energy_density g))
          (metric_closed_ball (0%R : Xm) s) <=
        (m%:R * Q%:R * (1 + L ^+ 2) +
          m%:R * L ^+ 2 * (4 * m%:R * Nb%:R / gamma ^+ 2 * menne2012_gamma7 R m Q))%:E *
          mk2_8_2_Xi T V (2 * s))%E.
Proof.
move=> statement area.
have [Nb [Nb_pos holes]] := @mk2_8_2_t_holes_of R m k statement.
exists Nb; split=> //.
move=> Q L M delta Q_pos L_pos M_ge1 delta_range.
have [eps_h [eps_h_range holes']] := holes Q L M delta Q_pos L_pos M_ge1 delta_range.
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
have [eps_h_pos eps_h_le1] := andP eps_h_range.
exists (Num.min eps_h eps_c); split.
  by rewrite lt_min eps_h_pos menne_epsilon.1 /= ge_min eps_h_le1.
move=> gamma r h T p q U V f g gamma_range data centred height C mu B A X0 requirement
  g_requirement hypotheses s s_range.
have [gamma_pos gamma_le] := andP gamma_range.
have gamma_h : 0 < gamma <= eps_h.
  by rewrite gamma_pos (le_trans gamma_le) // ge_min lexx.
have gamma_c : 0 < gamma <= eps_c.
  by rewrite gamma_pos (le_trans gamma_le) // ge_min lexx orbT.
have [[m2 _ _ _ _] projections [_ _ _ integral_V _] _ _] := data.
have is_V := integral_V.1.
have L0 : 0 <= L := ltW L_pos.
have [s_pos _] := andP s_range.
have lipschitz0 := mk2_8_2_lipschitz_core Q_pos menne_epsilon data gamma_c requirement.
have g_L := mk2_8_2_g_lipschitz Q_pos L0 g_requirement lipschitz0.
have grad_range x := mk2_8_2_gradient_bound x L0 g_L.
have hole := holes' gamma r h T p q U V f (mk2_8_2_energy_density g) gamma_h data centred
  requirement hypotheses grad_range s s_range.
have good := mk2_8_2_gradient_good_core Q_pos L_pos menne_epsilon (area T p q projections)
  data gamma_c height requirement g_requirement s_range.
have measure_Leb := euclidean_lebesgue_is_measure R m.
have measure_energy : is_measure
    (measure_with_density Leb (real_total_integrand (mk2_8_2_energy_density g))).
  exact: (measure_with_density_is_measure measure_Leb
    (@continuous_radon_density_nonnegative R _ Leb measure_Leb (mk2_8_2_energy_density g)
      (fun x => sqr_ge0 _))).
pose Ball := metric_closed_ball (0%R : Xm) s.
have cover : Ball `<=` (Ball `&` X0) `|` (Ball `\` X0).
  by move=> y hy; case: (pselect (X0 y))=> hX; [left | right].
apply: le_trans (measure_binary_cover measure_energy cover) _.
have Xi_mono := @mk2_8_2_Xi_mono R m k T U V s m2 is_V (ltW s_pos).
have Xi0 := mk2_8_2_Xi_nonnegative T (2 * s) is_V.
have c0 : 0 <= m%:R * (1 + L ^+ 2) :> R.
  by rewrite mulr_ge0 ?ler0n // addr_ge0 ?ler01 ?sqr_ge0.
have Delta0 : 0 <= m%:R * L ^+ 2 *
    (4 * m%:R * Nb%:R / gamma ^+ 2 * menne2012_gamma7 R m Q) :> R.
  rewrite !mulr_ge0 ?ler0n ?sqr_ge0 ?invr_ge0 ?sqr_ge0 //.
  exact: mk2_8_2_gamma7_nonnegative.
have good2 := le_trans good (lee_wpmul2l (_ : (0 <= (m%:R * (1 + L ^+ 2))%:E)%E) Xi_mono).
apply: le_trans (leeD (good2 _) hole) _; first by rewrite lee_fin.
rewrite -ge0_muleDl ?lee_fin // -EFinD.
apply: lee_wpmul2r; first exact: Xi0.
rewrite lee_fin lerD2r -mulrA ler_wpM2l ?ler0n //.
by rewrite ler_peMl ?addr_ge0 ?ler01 ?sqr_ge0 // ler1n.
Qed.

End GradientL2.
