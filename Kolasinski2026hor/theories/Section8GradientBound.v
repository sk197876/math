(** MK2, proof of Lemma 8.2(t), pp. 37–38, the parts that do not use
    Menne (2010), 3.15(7)(d): the localisation
      spt ‖V‖ ∩ p^{-1}[B(0, s)] ⊆ C(T, 0, s, s) ⊆ C(T, 0, 3s, 3s)
    obtained from (xvi), the monotonicity Ξ(s) ≤ Ξ(2s) of the function Ξ
    of (xv), and the estimate of the integral of |Dg|^2 over B(0, s) ∖ X
    by Δ Ξ(2s) with Δ = 4 m^2 Γ_(7) L^2 β(n) γ^{−2}, obtained from (s).

    Representation as in Section8LemmaSetting.v and
    Section8HoleEstimate.v. The function |Dg|^2 is a real function G on
    R^m with 0 ≤ G ≤ m L^2 everywhere: for the Lipschitz extension g of
    (xi) with Lip g ≤ L one takes G(x) = |Dg(x)|^2 where g is
    differentiable and G(x) = 0 elsewhere, since |Dg(x)|^2 ≤ m ‖Dg(x)‖^2
    ≤ m L^2. The integral of G over a set S is
    [measure_with_density] L^m G S (Federer 2.4.10). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom Bilinear MetricClosedBalls MeasureUP MeasureBasic MeasureSupport MeasurePushforward
  MeasureDensity ContinuousRadonDensity ExtendedPositivePower AdjointUP OrthogonalMaps
  MetricSubsetBackground InnerNormInequalities.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardVarifolds
  AllardLocalVarifolds AllardLocalFirstVariation AllardProjectionGapDecomposition
  AllardCompactnessStatement.
From Menne2010 Require Import ApproximationStatement.
From Federer Require Import PartialFunctionUP MetricDensities EuclideanBallVolume
  EuclideanLebesgueDimensions BorelRegularMeasureUP MeasureDensityUP SummableRealFunctionUP
  NonnegativeDensitySetUpperBound RealFiniteDensityIntegral RegularMeasureUP.
From Menne2010 Require Import MultiplePoints MatchingMetric MultilayerStatements.
From Menne2012 Require Import Lemma57Statement.
From MK2 Require Import HeightCylinderGeometry Section8TiltMeasures Section8LemmaSetting
  Section8LipschitzBound Section8HoleEstimate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientRegion.
Variables (R : realType) (m k : nat).
Local Notation E := (R_n R (m + k)).
Local Notation Em := (R_n R m).
Local Notation Ek := (R_n R k).
Local Notation hP := (@euclidean_inner_productP R (m + k)).
Local Notation X := (inner_metric_space hP).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N := (inner_norm hP).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R (m + k) m).
Local Notation GB := (grassmann_bundle R (m + k) m).
Local Notation pi := (@grassmann_bundle_point R (m + k) m).
Local Notation Loc W := (@metric_subset R GB (pi @^-1` W)).
Local Notation Xk := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation QQ Q := (menne_multiple_point_space Xk Q).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

(** Source for [mk2_8_2_gradient_region]: MK2, proof of Lemma 8.2(t),
    p. 38: if z ∈ spt ‖V‖ and |p(z)| ≤ s, then (xvi) gives
    |q(z)|^2 ≤ |z|^2/4 = (|p(z)|^2 + |q(z)|^2)/4, whence |q(z)| ≤ 3^{−1/2}s;
    thus spt ‖V‖ ∩ p^{-1}[B(0, s)] ⊆ C(T, 0, s, s). Proof step. *)
Lemma mk2_8_2_gradient_region (T : G) (p : Hom E Em) (q : Hom E (R_n R k)) (U : set X)
    (V : set (Loc U) -> \bar R) (s : R) :
  mk2_8_2_projections T p q -> mk2_8_2_height T V ->
  measure_support (local_varifold_weight V) `&`
      (fun z : X => (p z : Xm)) @^-1` metric_closed_ball (0 : Xm) s `<=`
    menne_cylinder T 0 s s%:E.
Proof.
move=> projections height z [support ball_z].
have [normT _] := mk2_8_2_projections_norms projections z.
have hT := projection_grassmannP T.
have pythagoras := allard_projector_pythagoras (orthogonal_projector_idempotent hT)
  (orthogonal_projector_symmetric hT) z.
rewrite (linB (hom_eval_linear z)) hom_of_linearE in pythagoras.
have bound := height z support.
have base : Nm (p z) <= s.
  move: ball_z; rewrite /metric_closed_ball /= inner_metric_distanceE.
  by rewrite sub0r inner_normN.
rewrite /menne_cylinder /= subr0 lee_fin; split; first by rewrite normT.
have a_ge0 := inner_norm_nonnegative hP ((set_val T : Hom E E) z).
have b_ge0 := inner_norm_nonnegative hP (z - (set_val T : Hom E E) z).
have c_ge0 := inner_norm_nonnegative hP z.
rewrite -normT in base.
move: pythagoras bound base a_ge0 b_ge0 c_ge0.
set a := N _; set b := N _; set c := N z.
move=> pythagoras bound base a_ge0 b_ge0 c_ge0.
have s_ge0 : 0 <= s by apply: le_trans base.
nra.
Qed.

(** Source for [mk2_8_2_cylinder_widen]: MK2, proof of Lemma 8.2(t),
    p. 38: C(T, 0, s, s) ⊆ C(T, 0, 3s, 3s) for 0 ≤ s, the second
    cylinder being that of (xv). Supporting lemma. *)
Lemma mk2_8_2_cylinder_widen (T : G) (s : R) : 0 <= s ->
  menne_cylinder T 0 s s%:E `<=` mk2_closed_cylinder T 0 (3 * s) (3 * s).
Proof.
move=> s_ge0 z [height_T height_perp].
have widen : s <= 3 * s by rewrite ler_peMl // ler1n.
rewrite /mk2_closed_cylinder /=; split.
- exact: le_trans height_T widen.
- by apply: le_trans widen; rewrite -lee_fin; exact: height_perp.
Qed.

(** Source for [mk2_8_2_cylinder_mono]: MK2, Lemma 8.2(xv):
    C(T, 0, a, a) ⊆ C(T, 0, b, b) for a ≤ b. Supporting lemma. *)
Lemma mk2_8_2_cylinder_mono (T : G) (a b : R) : a <= b ->
  mk2_closed_cylinder T 0 a a `<=` mk2_closed_cylinder T 0 b b.
Proof. by move=> ab z [height_T height_perp]; split; apply: le_trans ab. Qed.

(** Source for [mk2_8_2_Xi_mono]: MK2, proof of Lemma 8.2(t), p. 38:
    Ξ(s) ≤ Ξ(2s) for 0 ≤ s, since ‖δV‖ and the squared tilt measure
    are monotone and C(T, 0, 3s, 3s) ⊆ C(T, 0, 6s, 6s). Supporting
    lemma. *)
Lemma mk2_8_2_Xi_mono (T : G) (U : set X) (V : set (Loc U) -> \bar R) (s : R) :
  (2 <= m)%N -> @allard_local_varifold R (m + k) m U V -> 0 <= s ->
  (mk2_8_2_Xi T V s <= mk2_8_2_Xi T V (2 * s))%E.
Proof.
move=> m2 is_V s_ge0.
have widen : 3 * s <= 3 * (2 * s) by rewrite ler_pM2l ?ltr0n // ler_peMl // ler1n.
have sub := @mk2_8_2_cylinder_mono T _ _ widen.
have measure_variation := allard_local_total_first_variation_is_measure is_V.
pose Mv := @allard_local_to_ambient R (m + k) m U V.
have measure_M : is_measure Mv.
  exact: (measure_pushforward_is_measure set_val is_V.1).
have measure_squared : is_measure (mk2_squared_tilt T Mv).
  apply: (@measure_pushforward_is_measure R GB X pi).
  exact: (@measure_with_density_is_measure R GB Mv measure_M _
    (@continuous_radon_density_nonnegative R GB Mv measure_M (mk2_squared_tilt_weight T)
      (fun z => sqr_ge0 _))).
have exponent_pos : (0 < (1 - (m%:R : R)^-1)^-1).
  rewrite invr_gt0 subr_gt0 invf_lt1 ?ltr0n ?ltr1n //.
  by apply: leq_trans m2.
rewrite /mk2_8_2_Xi; apply: leeD.
- apply: extended_positive_power_monotone exponent_pos.
    exact: (measure_nonnegative measure_variation).
  exact: (measure_mono measure_variation sub).
- exact: (measure_mono measure_squared sub).
Qed.

(** Source for [mk2_8_2_t_holes_of]: MK2, proof of Lemma 8.2(t),
    p. 38: "Noting Lip g ≤ Lip f ≤ L, whence |Dg(x)|^2 ≤ m L^2 for L^m
    almost all x, and setting Δ = 4 m^2 Γ_(7) L^2 β(n) γ^{−2} we obtain,
    by (s), the estimate ‖Dg‖^2_{L^2(B(0, s) ∖ X)} ≤ Δ Ξ(2s)." Here
    Δ is written m L^2 (4 m β(n) γ^{−2} Γ_(7)), and β(n) and ε are those
    of [mk2_8_2_s_of]. Direct formalisation (conditional on 5.7). *)
Theorem mk2_8_2_t_holes_of :
  menne2012_5_7_statement R ->
  exists Nb : nat, (0 < Nb)%N /\
  forall (Q : nat) (L M delta : R), (0 < Q)%N -> 0 < L -> 1 <= M -> 0 < delta < 1 / 2 ->
  exists epsilon : R, 0 < epsilon <= 1 /\
  forall (gamma r : R) (h : \bar R) (T : G) (p : Hom E Em) (q : Hom E Ek) (U : set X)
      (V : set (Loc U) -> \bar R) (f : Em -> QQ Q) (grad : Em -> R),
    0 < gamma <= epsilon -> mk2_8_2_data Q M delta r h T p q V ->
    mk2_8_2_centred gamma r T V ->
    let C := menne_cylinder T 0 r h in
    let mu := local_varifold_weight V in
    let B := menne_3_15_bad_set mu (@allard_local_total_first_variation R (m + k) m U V)
      (menne_local_tilt T V) C r gamma in
    let A := C `\` B in
    let X0 := mk2_8_2_X mu p A Q in
    mk2_8_2_f_requirement mu p q A f -> mk2_8_2_s_hypotheses L delta r T mu X0 f ->
    (forall x, 0 <= grad x <= m%:R * L ^+ 2) ->
    forall s, 0 < s <= r / 2 ->
      (measure_with_density Leb (real_total_integrand grad)
          (metric_closed_ball (0%R : Xm) s `\` X0) <=
        (m%:R * L ^+ 2 * (4 * m%:R * Nb%:R / gamma ^+ 2 * menne2012_gamma7 R m Q))%:E *
          mk2_8_2_Xi T V (2 * s))%E.
Proof.
move=> statement.
have [Nb [Nb_pos hole]] := @mk2_8_2_s_of R m k statement.
exists Nb; split=> //.
move=> Q L M delta Q_pos L_pos M_ge1 delta_range.
have [epsilon [epsilon_range estimate]] := hole Q L M delta Q_pos L_pos M_ge1 delta_range.
exists epsilon; split=> //.
move=> gamma r h T p q U V f grad gamma_range data centred C mu B A X0 requirement
  hypotheses grad_range s s_range.
have [[m2 _ _ _ _] _ [_ _ _ integral_V _] _ _] := data.
have measure_mu : is_measure mu := mk2_8_2_weight_measure integral_V.1.
have measure_Leb := euclidean_lebesgue_is_measure R m.
have regular_Leb : is_regular_measure Leb.
  exact: (borel_regular_is_regular measure_Leb (euclidean_lebesgue_borel_regular R m)).
have laws := real_finite_density_total_laws
  (measure_with_density_laws Leb (real_total_integrand grad)).
have bound_pos : 0 < m%:R * L ^+ 2.
  by rewrite mulr_gt0 ?exprn_gt0 // ltr0n; apply: leq_trans m2.
have grad_bound : forall x, (metric_closed_ball (0%R : Xm) s `\` X0) x ->
    (((grad x)%:E : \bar R) <= (m%:R * L ^+ 2)%:E)%E.
  by move=> x _; rewrite lee_fin; exact: (andP (grad_range x)).2.
have density_bound := @nonnegative_density_set_upper_bound R Em Leb _ measure_Leb
  (fun x => (grad x)%:E) _ _ regular_Leb laws bound_pos grad_bound.
have [first second] := estimate gamma r h T p q U V f gamma_range data centred requirement
  hypotheses s s_range.
apply: le_trans density_bound _.
rewrite [(m%:R * L ^+ 2 * _)%:E]EFinM -muleA.
apply: lee_wpmul2l; first by rewrite lee_fin ltW.
apply: le_trans second; apply: le_trans first.
rewrite leeDl //; exact: (measure_nonnegative measure_mu).
Qed.

End GradientRegion.
