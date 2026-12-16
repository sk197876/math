(** Menne (2010), Lemma 3.15(4), pp. 390 and 394–395: for x_1 ∈ H the
    height bound |σ(x_1 − a)| ≤ h − δ_4 r, the points x_2 ∈ A(y) with
    θ^n(μ, x_2) ∈ N and |T^⊥(x_2 − x_1)| ≤ L |T(x_2 − x_1)| for
    y ∈ Y ∩ B̄_{λ_(4) r}(π(x_1)), and the identity
    (π × σ)(H ∩ π^{-1}(Y)) = graph_Q f, for the set Y and the function f
    of Approximation315Function.v. The file also contains the forms of
    Lemmas 3.2 and 3.12 for a varifold in an open set U containing the
    relevant balls, obtained from [menne_3_2_statement] and
    [menne_3_12_statement] by restriction to an open subset.

    Changes of presentation. Menne assumes a = 0 and r = 1; here a and r
    are general. Lemma 3.2 is applied with δ, M, a, r, d, t and ζ replaced
    by δ', max{M, 2}, x_1, 2r, r, r and −T(x_1 − a), for any
    δ' ≤ min{δ_5, δ_2/3, δ_3/2} (Menne: δ' = min{δ_5, δ_6}); Lemma 3.11
    with δ, d, r, t and f replaced by δ_2/3, r, 2r, r and
    [x ↦ x − T(x − a)]; Lemma 3.12(2) with δ_1, λ, d, r, t, ζ and ξ
    replaced by δ_5, λ_{3.12}(n, δ_2, s_0), r, 2r, r, −T(x_0 − a) and x_1,
    where x_0 is any point of X. The numbers (s^{-2} − 1)^{1/2} and
    (s_0^{-2} − 1)^{1/2} are written κ and κ_0, with s^2(1 + κ^2) = 1 and
    s_0^2(1 + κ_0^2) = 1; λ_(4) = λ_{3.12}(n, δ_2, s_0)/4 as in the paper.
    The set X = {ξ ∈ A(y) : θ^n(μ, ξ) ∈ N} of the paper is the set of
    points of A(y) with positive upper density
    ([menne_3_15_positive_fibre]); for y ∈ Y the two sets agree. The
    existence of x ∈ X with |σ(x_1 − x)| ≤ λ r is derived from the
    additivity of μ on the closed set σ^{-1}(B̄_{λr/2}(σ(x_1))), which is
    μ measurable by Federer 2.2.3, applied to the cone at x_1 of Lemma 3.2
    and the cones at the points of X of Lemma 3.11; the paper states the
    same comparison with π^{-1}(B̄_1(0)) ∩ σ^{-1}(B̄_{min{λ/2, δ_4}}(σ(x_1))),
    which contains the cone at x_1. The smallness conditions on ε and ε_1
    are stated explicitly, one for each of Lemmas 3.2, 3.4, 3.11 and 3.12
    as in the choice of constants on p. 391. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology.
From mathcomp Require Import lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities Hom HomInner MetricSubsetBackground MetricClosedBalls CoveringFamilyUP
  MeasureUP MeasureBasic
  MeasureSupport MetricDensities PartialFunctionUP NonnegativeSum NonnegativeSumSupport
  MetricSetDistanceUP MetricSetDistanceConstruction ExtendedPositivePower EuclideanBallVolume
  RealPower TopologicalBorel NormMetricScaleContinuity NonnegativeSumRestriction.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement AllardLocalVarifoldOpenRestriction
  AllardLocalIntegralDensity AllardLocalWeightRegularity.
From Menne2010 Require Import MultiplePoints MultilayerStatements ConeLowerBoundStatement
  Menne2009Statements DensityLowerBoundStatement
  ApproximationStatement.
From Menne2012 Require Import ProjectionPairGeometry Approximation315Balls Approximation315Height
  Approximation315Function.
From Menne2012 Require Import Lemma57Statement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OpenForms.
Variable R : realType.
Local Notation E n m := (R_n R (n + m)).
Local Notation X n m := (inner_metric_space (@euclidean_inner_productP R (n + m))).
Local Notation G n m := (projection_grassmann R (n + m) n).
Local Notation L n m W :=
  (@metric_subset R (grassmann_bundle R (n + m) n)
    (@grassmann_bundle_point R (n + m) n @^-1` W)).
Local Notation N n m := (inner_norm (@euclidean_inner_productP R (n + m))).
Local Notation omega n := (euclidean_unit_ball_volume R n).

(** Source for [menne_3_2_open_property]: Menne (2010), Lemma 3.2,
    p. 379, for a varifold V in an open set U ⊇ B_r(a): the conclusion of
    Lemma 3.2 for ε. Definition. *)
Definition menne_3_2_open_property (m n : nat) (delta s M epsilon : R) : Prop :=
  forall (U : set (X n m)) (V : set (L n m U) -> \bar R) (a : X n m) (r : R) (T : G n m)
      (d t : R) (zeta : E n m),
    let W := metric_open_ball a r in
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R (n + m) n U V in
    let tilt := menne_local_tilt T V in
    W `<=` U -> 0 < r -> 0 <= d -> 0 < t -> Num.max d r <= M * t ->
    N n m zeta <= d -> (set_val T : Hom (E n m) (E n m)) zeta = zeta -> d + t <= r ->
    is_local_integral_varifold V -> menne_locally_bounded_variation V ->
    (variation W <= epsilon%:E * extended_positive_power (mu W) (1 - n%:R^-1))%E ->
    (mu W <= (M * omega n * r ^+ n)%:E)%E ->
    (tilt W <= epsilon%:E * mu W)%E ->
    (forall rho, 0 < rho < r ->
      ((delta * omega n * rho ^+ n)%:E <= mu (metric_closed_ball a rho))%E) ->
    (((1 - delta) * omega n * t ^+ n)%:E <= mu (menne_cone_part T s a (a + zeta)%R t))%E.

(** Source for [menne_3_2_open]: Menne (2010), Lemma 3.2, p. 379, for a
    varifold V in U ⊇ B_r(a): applied to V⌞G_n(B_r(a)). Consequence of
    [menne_3_2_statement]. *)
Theorem menne_3_2_open : menne_3_2_statement R ->
  forall (m n : nat) (delta s M : R),
    (0 < m)%N -> (0 < n)%N -> 0 < delta < 1 -> 0 <= s < 1 -> 0 <= M ->
  exists2 epsilon : R, 0 < epsilon & menne_3_2_open_property m n delta s M epsilon.
Proof.
move=> h32 m n delta s M m0 n0 delta01 s01 M0.
have [epsilon [epsilon0 property]] := h32 m n delta s M m0 n0 delta01 s01 M0.
exists epsilon=> // U V a r T d t zeta W mu variation tilt ball_U r0 d0 t0 dM zeta_d zeta_T dtr
  integral_V bounded_V small_var mass small_tilt lower.
have [integral' _ bounded' _ [weight' variation' tilt' _]] := menne_ball_restrict integral_V ball_U.
have W_W : W `<=` W by [].
have closed_W rho : 0 < rho < r -> metric_closed_ball a rho `<=` W.
  by move=> /andP [_ rho_r] y hy; exact: le_lt_trans hy rho_r.
have cone_W : menne_cone_part T s a (a + zeta) t `<=` W.
  move=> y [hy _]; rewrite /W /metric_open_ball /=.
  apply: le_lt_trans (metric_triangle a (a + zeta) y) _.
  rewrite inner_metric_distanceE opprD addNKr inner_normN; lra.
rewrite /mu -(weight' _ cone_W).
apply: (property a r T d t zeta _ r0 d0 t0 dM zeta_d zeta_T dtr integral')=> //.
- exact: bounded' bounded_V.
- by rewrite variation' // weight'.
- by rewrite weight'.
- by rewrite tilt' // weight'.
- by move=> rho rho_range; rewrite weight'; [exact: lower | exact: closed_W].
Qed.


(** Source for [menne_3_12_open_property]: Menne (2010), Lemma 3.12,
    p. 386, for a varifold V in an open set U ⊇ ⋃_{x ∈ X} B_r(x): the
    conclusions (1) and (2) of Lemma 3.12 for ε. Definition. *)
Definition menne_3_12_open_property (m n Q : nat) (delta1 delta2 s s0 M lambda epsilon : R) :
    Prop :=
  forall (U : set (X n m)) (V : set (L n m U) -> \bar R) (Xs : set (X n m)) (T : G n m)
      (d r t : R) (zeta : E n m),
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R (n + m) n U V in
    let tilt := menne_local_tilt T V in
    let Tm := (set_val T : Hom (E n m) (E n m)) in
    menne_ball_union Xs r `<=` U ->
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

(** Source for [menne_3_12_open]: Menne (2010), Lemma 3.12, p. 386, for a
    varifold V in U ⊇ ⋃_{x ∈ X} B_r(x): applied to V⌞G_n(⋃_{x ∈ X} B_r(x)).
    Consequence of [menne_3_12_statement]. *)
Theorem menne_3_12_open : menne_3_12_statement R ->
  forall (m n Q : nat) (delta1 delta2 s s0 M lambda : R),
    (0 < m)%N -> (0 < n)%N -> (0 < Q)%N -> 0 < delta1 <= 1 -> 0 < delta2 <= 1 ->
    0 <= s < 1 -> 0 <= s0 < 1 -> 0 <= M -> menne_3_12_lambda n delta2 s0 lambda ->
  exists2 epsilon : R, 0 < epsilon &
    menne_3_12_open_property m n Q delta1 delta2 s s0 M lambda epsilon.
Proof.
move=> h312 m n Q delta1 delta2 s s0 M lambda m0 n0 Q0 d1 d2 s01 s001 M0 hlambda.
have [epsilon [epsilon0 property]] :=
  h312 m n Q delta1 delta2 s s0 M lambda m0 n0 Q0 d1 d2 s01 s001 M0 hlambda.
exists epsilon=> // U V Xs T d r t zeta mu variation tilt Tm sub_U ne T_const zeta_d zeta_T d0
  r0 t0 dM dtr integral_V bounded_V nat_X sum_X mass good cones.
have [/andP [lambda0 lambda1] _] := hlambda.
pose W := menne_ball_union Xs r.
have open_W : open W by exact: menne_ball_union_is_open.
have [integral' bounded' weight' variation' [tilt' support' densities']] :=
  menne_open_restrict_package integral_V sub_U open_W.
have center x : Xs x -> W x by move=> hx; exists x=> //; rewrite /metric_open_ball /= mdistxx.
have closed_W x rho : Xs x -> rho < r -> metric_closed_ball x rho `<=` W.
  by move=> hx rho_r y hy; exists x=> //; exact: le_lt_trans hy rho_r.
have t_r : t <= r by lra.
have lt_t : lambda * t < t by rewrite gtr_pMl.
have cones_W : \bigcup_(x in Xs) menne_cone_part T s0 x (x + zeta) t `<=` W.
  move=> y [x hx [hy _]]; exists x=> //; rewrite /metric_open_ball /=.
  apply: le_lt_trans (metric_triangle x (x + zeta) y) _.
  rewrite inner_metric_distanceE opprD addNKr inner_normN; lra.
pose V' := @allard_local_open_restrict R (n + m) n U W V.
have nat' : forall x, Xs x -> exists k : nat, (0 < k)%N /\
    partial_function_graph (metric_density n (local_varifold_weight V')) x (k%:R)%:E.
  move=> x hx; have [k [k0 hk]] := nat_X x hx; exists k; split=> //.
  have [hu hl] := hk; have [eu el] := densities' x (center x hx).
  by split; [rewrite eu | rewrite el].
have sum' : nonnegative_sum Xs (upper_metric_density n (local_varifold_weight V')) =
    (Q%:R)%:E.
  by rewrite -sum_X; apply: nonnegative_sum_ext=> x hx; rewrite (densities' x (center x hx)).1.
have mass' : forall x, Xs x -> (local_varifold_weight V' (metric_open_ball x r) <=
    (M * omega n * r ^+ n)%:E)%E.
  by move=> x hx; rewrite weight'; [exact: mass | move=> y hy; exists x].
have good' : forall x rho, Xs x -> 0 < rho < r -> menne_good_ball (local_varifold_weight V')
    (@allard_local_total_first_variation R (n + m) n W V') (menne_local_tilt T V') epsilon x rho.
  move=> x rho hx /[dup] rho_range /andP [_ rho_r].
  have sub := closed_W x rho hx rho_r.
  by rewrite /menne_good_ball weight' // variation' // tilt' //; exact: good.
have cones' : (local_varifold_weight V' (\bigcup_(x in Xs) menne_cone_part T s0 x (x + zeta)%R t) <=
    ((Q%:R + 1 - delta2) * omega n * t ^+ n)%:E)%E by rewrite weight'.
have [part1 part2] := property Xs T d r t zeta V' ne T_const zeta_d zeta_T d0 r0 t0 dM dtr
  integral' (bounded' bounded_V) nat' sum' mass' good' cones'.
split.
  move=> tau tau_range; have /andP [tau0 tau_le] := tau_range.
  rewrite /mu -weight'; first exact: part1.
  by move=> y [x hx hy]; apply: closed_W hx _ y hy; lra.
move=> xi dist hdist dist_le lower.
apply: (part2 xi dist hdist dist_le) => rho /[dup] rho_range /andP [rho0 rho_lt].
have dist_pos : 0 < dist xi.
  by have := lt_trans rho0 rho_lt; rewrite pmulr_rgt0 //; case/andP: d1.
have [x hx close] : exists2 x, Xs x & mdist xi x < dist xi + (t - lambda * t).
  apply: contrapT=> far.
  have := metric_set_distance_greatest hdist (r := dist xi + (t - lambda * t)) (x := xi).
  have gap : 0 < t - lambda * t by lra.
  move=> /(_ _) bound; have : dist xi + (t - lambda * t) <= dist xi.
    apply: bound=> b hb; rewrite leNgt; apply/negP=> hlt; apply: far; by exists b.
  lra.
rewrite weight'; first exact: lower.
move=> z hz; exists x=> //; rewrite /metric_open_ball /=.
apply: le_lt_trans (metric_triangle x xi z) _.
rewrite metric_sym; move: hz; rewrite /metric_closed_ball /= => hz.
have : delta1 * dist xi <= dist xi by apply: ler_piMl; [exact: ltW | case/andP: d1].
lra.
Qed.

End OpenForms.

Section ApproximationGraph.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation X := (inner_metric_space P).
Local Notation Xn := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Xm := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N := (inner_norm P).
Local Notation Nn := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation GB := (grassmann_bundle R (n + m) n).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation L W := (@metric_subset R GB (@grassmann_bundle_point R (n + m) n @^-1` W)).
Local Notation omega := (euclidean_unit_ball_volume R n).

Variables (T : G) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)) (a : X) (r : R).
Variable h : \bar R.
Hypotheses (projections : menne_3_14_projections T pi sigma) (r0 : 0 < r).
Local Notation Tm := (set_val T : Hom E E).
Local Notation C := (menne_cylinder T a r h).
Local Notation U := (menne_ball_union C (2 * r)).
Local Notation shift := (menne_3_15_shift T a).

(** Source for [menne_cone_flat_bound]: if s|z| ≤ |T(z)| and
    s^2(1 + κ^2) = 1, then |T^⊥(z)| ≤ κ |T(z)|; used in Menne (2010),
    proof of Lemma 3.15(4), p. 395. Supporting lemma. *)
Lemma menne_cone_flat_bound (s kappa : R) (z : E) :
  0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 ->
  s * N z <= N (Tm z) -> N (z - Tm z) <= kappa * N (Tm z).
Proof.
move=> s0 kappa0 s_kappa flat.
have [hT hperp hsq] := menne_projection_norms projections z.
rewrite hperp hT; rewrite hT in flat.
have a0 : 0 <= Nn (pi z) := inner_norm_nonnegative _ _.
have b0 : 0 <= Nm (sigma z) := inner_norm_nonnegative _ _.
have c0 : 0 <= N z := inner_norm_nonnegative _ _.
have sc0 : 0 <= s * N z by rewrite mulr_ge0 // ltW.
have h1 : s ^+ 2 * N z ^+ 2 <= Nn (pi z) ^+ 2 by nra.
have e1 : s ^+ 2 * kappa ^+ 2 = 1 - s ^+ 2 by lra.
have h2 : s ^+ 2 * Nm (sigma z) ^+ 2 <= s ^+ 2 * (kappa * Nn (pi z)) ^+ 2.
  have -> : s ^+ 2 * (kappa * Nn (pi z)) ^+ 2 = (s ^+ 2 * kappa ^+ 2) * Nn (pi z) ^+ 2.
    by ring.
  rewrite e1; have -> : s ^+ 2 * Nm (sigma z) ^+ 2 =
      s ^+ 2 * N z ^+ 2 - s ^+ 2 * Nn (pi z) ^+ 2 by rewrite hsq; ring.
  lra.
rewrite ler_pM2l ?exprn_gt0 // in h2.
by rewrite -(ler_pXn2r (_ : (0 < 2)%N)) ?nnegrE // mulr_ge0.
Qed.

(** Source for [menne_projection_norm_split]: |z| ≤ |π(z)| + |σ(z)|,
    used in Menne (2010), proof of Lemma 3.15(4), p. 395. Supporting
    lemma. *)
Lemma menne_projection_norm_split (z : E) : N z <= Nn (pi z) + Nm (sigma z).
Proof.
have [_ _ hsq] := menne_projection_norms projections z.
have a0 : 0 <= Nn (pi z) := inner_norm_nonnegative _ _.
have b0 : 0 <= Nm (sigma z) := inner_norm_nonnegative _ _.
rewrite -(ler_pXn2r (_ : (0 < 2)%N)) ?nnegrE ?addr_ge0 ?inner_norm_nonnegative //.
by rewrite hsq; nra.
Qed.

Variables (V : set (L U) -> \bar R) (epsilon1 : R).
Hypotheses (integral_V : is_local_integral_varifold V)
  (bounded_V : menne_locally_bounded_variation V).
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (n + m) n U V).
Local Notation tilt := (menne_local_tilt T V).
Local Notation B := (menne_3_15_bad_set mu variation tilt C r epsilon1).
Local Notation A := (C `\` B).
Local Notation upper := (upper_metric_density n mu).

(** Source for [menne_3_15_H_cone_mass]: Menne (2010), proof of Lemma
    3.15(4), p. 394: Lemma 3.2 at x_1 ∈ H gives
    μ({ξ ∈ B_r(f(x_1)) : |T(ξ − x_1)| > s|ξ − x_1|}) ≥ (1 − δ')ω_n r^n.
    Proof step. *)
Lemma menne_3_15_H_cone_mass (s delta' delta5 M epsilon epsilon32 : R) (x1 : X) :
  1 <= M -> delta' <= delta5 ->
  menne_3_2_open_property m n delta' s (Num.max M 2) epsilon32 ->
  0 <= epsilon -> epsilon <= epsilon32 ->
  (mu U <= (M * omega * r ^+ n)%:E)%E ->
  menne_3_15_H mu variation tilt C r epsilon delta5 x1 ->
  (((1 - delta') * omega * r ^+ n)%:E <= mu (menne_cone_part T s x1 (shift x1) r))%E.
Proof.
move=> M1 delta'_5 property32 epsilon0 epsilon_32 mass_U [Cx1 [small_var [small_tilt lower]]].
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have omega0 : 0 < omega := (euclidean_unit_ball_volumeE R n).2.
have r2 : 0 < 2 * r by rewrite mulr_gt0.
have M2 : M <= Num.max M 2 by rewrite le_max lexx.
have mass_U' : (mu U <= (Num.max M 2 * omega * r ^+ n)%:E)%E.
  apply: le_trans mass_U _; rewrite lee_fin; apply: ler_wpM2r.
    by rewrite exprn_ge0 // ltW.
  by apply: ler_wpM2r; [exact: ltW | exact: M2].
have cone := property32 U V x1 (2 * r) T r r (- Tm (x1 - a)) (menne_3_15_center_ball Cx1) r2
  (ltW r0) r0.
have := cone _ _ _ _ integral_V bounded_V.
have max_r : Num.max r (2 * r) <= Num.max M 2 * r.
  have -> : Num.max r (2 * r) = 2 * r by apply/max_idPr; lra.
  by apply: ler_wpM2r; [exact: ltW | rewrite le_max lexx orbT].
move=> /(_ max_r).
have zeta_r : N (- Tm (x1 - a)) <= r by rewrite inner_normN; case: Cx1.
move=> /(_ zeta_r).
have zeta_T : Tm (- Tm (x1 - a)) = - Tm (x1 - a).
  by rewrite linearN /= (menne_projection_idem projections).
move=> /(_ zeta_T).
have rr : r + r <= 2 * r by rewrite mulr2n mulrDl mul1r.
move=> /(_ rr).
have var' : (variation (metric_open_ball x1 (2 * r)) <=
    epsilon32%:E * extended_positive_power (mu (metric_open_ball x1 (2 * r))) (1 - n%:R^-1))%E.
  apply: le_trans small_var _; apply: lee_wpmul2r; rewrite ?lee_fin //.
  exact: extended_positive_power_nonnegative.
move=> /(_ var' (menne_3_15_ball_mass r0 integral_V Cx1 mass_U'
  (le_trans ler01 (le_trans M1 M2)))).
have tilt' : (tilt (metric_open_ball x1 (2 * r)) <=
    epsilon32%:E * mu (metric_open_ball x1 (2 * r)))%E.
  apply: le_trans small_tilt _; apply: lee_wpmul2r; last by rewrite lee_fin.
  exact: measure_nonnegative.
move=> /(_ tilt').
have lower' rho : 0 < rho < 2 * r ->
    ((delta' * omega * rho ^+ n)%:E <= mu (metric_closed_ball x1 rho))%E.
  move=> rho_range; apply: le_trans (lower rho rho_range); rewrite lee_fin.
  have rho0 : 0 <= rho by case/andP: rho_range=> /ltW.
  by rewrite -!mulrA; apply: ler_wpM2r=> //; rewrite mulr_ge0 ?exprn_ge0 // ltW.
by move=> /(_ lower').
Qed.

(** Source for [menne_3_15_4_height]: Menne (2010), Lemma 3.15(4), first
    assertion, pp. 394–395: |σ(x_1) − σ(a)| ≤ h − δ_4 r for x_1 ∈ H. Proof
    step. *)
Lemma menne_3_15_4_height (s kappa delta' delta3 delta4 delta5 M epsilon epsilon32 : R)
    (x1 : X) :
  0 < delta3 -> 1 <= M -> 0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 ->
  2 * kappa <= delta4 -> delta' <= delta5 -> delta' <= delta3 / 2 ->
  menne_3_2_open_property m n delta' s (Num.max M 2) epsilon32 ->
  0 <= epsilon -> epsilon <= epsilon32 ->
  (mu (menne_cylinder T a r (h + (delta4 * r)%:E)%E `\`
      menne_cylinder T a r (h - (2 * delta4 * r)%:E)%E) <=
    ((1 - delta3) * omega * r ^+ n)%:E)%E ->
  (mu U <= (M * omega * r ^+ n)%:E)%E ->
  menne_3_15_H mu variation tilt C r epsilon delta5 x1 ->
  ((Nm (sigma x1 - sigma a))%:E <= h - (delta4 * r)%:E)%E.
Proof.
move=> delta3_pos M1 s0 kappa0 s_kappa kappa_delta4 delta'_5 delta'_3 property32 epsilon0
  epsilon_32 slab mass_U Hx1.
have omega0 : 0 < omega := (euclidean_unit_ball_volumeE R n).2.
have cone_mass := menne_3_15_H_cone_mass M1 delta'_5 property32 epsilon0 epsilon_32 mass_U Hx1.
apply: (menne_3_15_height_of_cone_mass projections r0 integral_V delta3_pos s0 kappa0 s_kappa
  kappa_delta4 slab Hx1.1).
apply: le_trans cone_mass; rewrite lee_fin.
apply: ler_wpM2r; first by rewrite exprn_ge0 // ltW.
by apply: ler_wpM2r; [exact: ltW | lra].
Qed.

(** Source for [menne_3_15_cone_in_C]: Menne (2010), proof of Lemma
    3.15(1)(2) and (4), pp. 392 and 395: the cones at points x of
    C(T, a, r, h) with |σ(x − a)| ≤ h − δ_4 r lie in C(T, a, r, h) and in
    σ^{-1}(B̄_{2κr}(σ(x))). Proof step. *)
Lemma menne_3_15_cone_in_C (s kappa delta4 : R) (x xi : X) :
  0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 -> 2 * kappa <= delta4 ->
  C x -> ((Nm (sigma x - sigma a))%:E <= h - (delta4 * r)%:E)%E ->
  menne_cone_part T s x (shift x) r xi ->
  C xi /\ Nm (sigma xi - sigma x) <= 2 * kappa * r.
Proof.
move=> s0 kappa0 s_kappa kappa_delta4 Cx height cone.
have [pxi sxi] := menne_3_15_cone_box projections s0 kappa0 s_kappa Cx cone.
split=> //.
have close : Nm (sigma xi - sigma x) <= delta4 * r.
  exact: le_trans sxi (ler_wpM2r (ltW r0) kappa_delta4).
have up : Nm (sigma (xi - a)) <= Nm (sigma xi - sigma x) + Nm (sigma x - sigma a).
  have -> : sigma (xi - a) = (sigma xi - sigma x) + (sigma x - sigma a).
    by rewrite linearB /= addrA subrK.
  exact: inner_norm_triangle.
apply/(menne_cylinder_projections projections); split=> //.
apply: (@le_trans _ _ ((delta4 * r)%:E + (Nm (sigma x - sigma a))%:E)%E).
  by rewrite -EFinD lee_fin; lra.
by rewrite -leeBrDl.
Qed.

(** Source for [menne_3_15_fibre_T]: T(x' − x) = 0 if π(x) = π(x').
    Supporting lemma. *)
Lemma menne_3_15_fibre_T (x x' : X) : pi x = pi x' -> Tm (x' - x) = 0.
Proof.
move=> pi_eq; apply: (menne_fibre_injective projections).
- have [-> _] := menne_projection_T_parts projections (x' - x).
  by rewrite linearB /= linear0 pi_eq subrr.
- have [_ ->] := menne_projection_T_parts projections (x' - x).
  by rewrite linear0.
Qed.

(** Source for [menne_3_15_4_close]: Menne (2010), proof of Lemma
    3.15(4), p. 395: Lemma 3.11 with δ_2/3, the cone of Lemma 3.2 at x_1 and
    μ(C(T, a, r, h)) ≤ (Q + 1 − δ_2)ω_n r^n give x ∈ X with
    |σ(x_1 − x)| ≤ λ r. Proof step. *)
Lemma menne_3_15_4_close (Q : nat) (s kappa delta' delta2 delta4 lambda M epsilon311 : R)
    (Xs : set X) (x1 : X) :
  0 < delta2 <= 1 -> 0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 ->
  2 * kappa <= delta4 -> 4 * kappa <= lambda -> delta' <= delta2 / 3 -> 1 <= M ->
  menne_3_11_open_property m n Q M (delta2 / 3) s epsilon311 ->
  epsilon1 <= epsilon311 ->
  (mu C <= ((Q%:R + 1 - delta2) * omega * r ^+ n)%:E)%E ->
  (mu U <= (M * omega * r ^+ n)%:E)%E ->
  Xs `<=` A -> (forall x x', Xs x -> Xs x' -> pi x = pi x') ->
  (forall x, Xs x -> exists k : nat,
    (0 < k)%N /\ partial_function_graph (metric_density n mu) x (k%:R)%:E) ->
  nonnegative_sum Xs upper = (Q%:R)%:E ->
  (forall x, Xs x -> ((Nm (sigma x - sigma a))%:E <= h - (delta4 * r)%:E)%E) ->
  C x1 -> ((Nm (sigma x1 - sigma a))%:E <= h - (delta4 * r)%:E)%E ->
  (((1 - delta') * omega * r ^+ n)%:E <= mu (menne_cone_part T s x1 (shift x1) r))%E ->
  exists2 x, Xs x & Nm (sigma x1 - sigma x) <= lambda * r.
Proof.
move=> /andP [delta2_pos delta2_le1] s0 kappa0 s_kappa kappa_delta4 kappa_lambda delta'_le M1
  property311 e1_311 mass_C mass_U sub_A pi_X nat_X sum_X height_X Cx1 height_x1 mass_x1.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have r2 : 0 < 2 * r by rewrite mulr_gt0.
have omega0 : 0 < omega := (euclidean_unit_ball_volumeE R n).2.
have C_X x : Xs x -> C x by move=> hx; have [] := sub_A x hx.
have big : (((Q%:R - 1 + delta2 / 3)%:E <= nonnegative_sum Xs (lower_metric_density n mu))%E).
  have -> : nonnegative_sum Xs (lower_metric_density n mu) = nonnegative_sum Xs upper.
    by apply: nonnegative_sum_ext=> x hx; have [k [_ [-> ->]]] := nat_X x hx.
  by rewrite sum_X lee_fin; lra.
have sub_U : menne_ball_union Xs (2 * r) `<=` U.
  by move=> y [z hz hy]; exact: menne_3_15_center_ball (C_X z hz) y hy.
have flat x x' : Xs x -> Xs x' -> N (Tm (x' - x)) <= s * N (x' - x).
  move=> hx hx'; rewrite (menne_3_15_fibre_T (pi_X x x' hx hx')) inner_norm0.
  by apply: mulr_ge0; [exact: ltW | exact: inner_norm_nonnegative].
have flat_shift x x' : Xs x -> Xs x' -> N (Tm (shift x' - shift x)) <= s * N (shift x' - shift x).
  move=> _ _; rewrite (menne_3_15_shift_diff a projections) inner_norm0.
  by apply: mulr_ge0; [exact: ltW | exact: inner_norm_nonnegative].
have shift_X x : Xs x -> N (shift x - x) <= r /\ Tm (shift x - x) = shift x - x.
  move=> hx; have [Cx _] := sub_A x hx.
  have := menne_3_15_shift_hypotheses projections Cx.
  by [].
have rM : r <= M * r by rewrite ler_peMl // ltW.
have rr : r + r <= 2 * r by rewrite mulr2n mulrDl mul1r.
have mass' x : Xs x -> measure_support mu x ->
    (mu (metric_open_ball x (2 * r)) <= (M * omega * (2 * r) ^+ n)%:E)%E.
  move=> hx _.
  have := menne_3_15_ball_mass r0 integral_V (C_X x hx) mass_U (le_trans ler01 M1).
  by [].
have upper_X x : Xs x -> (0 < upper x)%E.
  by move=> hx; have [k [k0 [-> _]]] := nat_X x hx; rewrite lte_fin ltr0n.
have good' x rho : Xs x -> measure_support mu x -> 0 < rho < 2 * r ->
    menne_good_ball mu variation tilt epsilon311 x rho.
  move=> hx _ rho_range; have [Cx notBx] := sub_A x hx.
  have good := menne_3_15_A_good_balls Cx notBx (upper_X x hx) rho_range.
  have := menne_good_ball_mono integral_V e1_311 good.
  by [].
have cones := property311 U V Xs T r (2 * r) r shift sub_U flat flat_shift shift_X
  (ltW r0) r2 r0 rM rr integral_V bounded_V big mass' good'.
pose K1 := menne_cone_part T s x1 (shift x1) r.
pose K := \bigcup_(x in Xs) menne_cone_part T s x (shift x) r.
apply: contrapT=> far.
have far' x : Xs x -> lambda * r < Nm (sigma x1 - sigma x).
  move=> hx; rewrite ltNge; apply/negP=> close; apply: far; by exists x.
pose Z := (fun xi : X => (sigma xi : Xm)) @^-1` metric_closed_ball (sigma x1 : Xm) (lambda * r / 2).
have closed_Z : closed Z.
  apply: preimage_closed; last exact: metric_closed_ball_closed.
  move=> xi _; apply: (@metric_fixed_lipschitz_continuous R X Xm _ 1 ler01)=> u v.
  rewrite !inner_metric_distanceE mul1r.
  have -> : sigma u - sigma v = sigma (u - v) by rewrite linearB.
  exact: (menne_projection_contract projections (u - v)).2.
have meas_Z : measure_measurable mu Z.
  exact: allard_local_weight_borel_measurable integral_V.1 (closed_borel_set closed_Z).
have K1_Z : K1 `<=` Z.
  move=> xi cone; have [_ close] := menne_3_15_cone_in_C s0 kappa0 s_kappa kappa_delta4 Cx1
    height_x1 cone.
  rewrite /Z /metric_closed_ball /= inner_metric_distanceE -opprB inner_normN.
  have : 2 * kappa * r <= lambda * r / 2 by nra.
  lra.
have K_Z : K `&` Z `<=` set0.
  move=> xi [[x hx cone] Zxi].
  have [_ close] := menne_3_15_cone_in_C s0 kappa0 s_kappa kappa_delta4 (C_X x hx)
    (height_X x hx) cone.
  move: Zxi; rewrite /Z /metric_closed_ball /= inner_metric_distanceE => Zxi.
  have tri : Nm (sigma x1 - sigma x) <= Nm (sigma x1 - sigma xi) + Nm (sigma xi - sigma x).
    have -> : sigma x1 - sigma x = (sigma x1 - sigma xi) + (sigma xi - sigma x).
      by rewrite addrA subrK.
    exact: inner_norm_triangle.
  have := far' x hx.
  have : 2 * kappa * r <= lambda * r / 2 by nra.
  lra.
have eq1 : (K1 `|` K) `&` Z = K1.
  apply/seteqP; split=> xi; first by case=> [[|]] // hK hZ; case: (K_Z xi (conj hK hZ)).
  by move=> hK1; split; [left | exact: K1_Z].
have eq2 : (K1 `|` K) `\` Z = K.
  apply/seteqP; split=> xi; first by case=> [[|]] // hK1 /(_ (K1_Z xi hK1)).
  by move=> hK; split; [right | move=> hZ; case: (K_Z xi (conj hK hZ))].
have sub_C : K1 `|` K `<=` C.
  move=> xi [cone|[x hx cone]].
  - exact: (menne_3_15_cone_in_C s0 kappa0 s_kappa kappa_delta4 Cx1 height_x1 cone).1.
  - exact: (menne_3_15_cone_in_C s0 kappa0 s_kappa kappa_delta4 (C_X x hx) (height_X x hx)
      cone).1.
have := measure_mono measure_mu sub_C; rewrite meas_Z eq1 eq2 => le_C.
have := le_trans (leeD mass_x1 cones) (le_trans le_C mass_C).
rewrite -EFinD lee_fin -!mulrA -mulrDl.
have : 0 < omega * r ^+ n by rewrite mulr_gt0 // exprn_gt0.
set p := omega * r ^+ n.
by nra.
Qed.

(** Source for [menne_3_15_4_point]: Menne (2010), proof of Lemma
    3.15(4), p. 395: Lemma 3.12(2) applied at ξ = x_1 gives x_2 ∈ X with
    |T^⊥(x_2 − x_1)| ≤ L |T(x_2 − x_1)|. Proof step. *)
Lemma menne_3_15_4_point (Q : nat)
    (s s0 kappa kappa0 delta2 delta4 delta5 lambda312 L M epsilon312 : R) (Xs : set X) (x1 : X) :
  0 < delta5 <= 1 -> 1 <= M -> 0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 ->
  kappa <= L -> 0 < s0 -> 0 <= kappa0 -> s0 ^+ 2 * (1 + kappa0 ^+ 2) = 1 ->
  2 * kappa0 <= delta4 -> lambda312 < 1 ->
  menne_3_12_open_property m n Q delta5 delta2 s s0 M lambda312 epsilon312 ->
  epsilon1 <= epsilon312 ->
  (mu C <= ((Q%:R + 1 - delta2) * omega * r ^+ n)%:E)%E ->
  (mu U <= (M * omega * r ^+ n)%:E)%E ->
  Xs `<=` A -> (forall x x', Xs x -> Xs x' -> pi x = pi x') ->
  (forall x, Xs x -> exists k : nat,
    (0 < k)%N /\ partial_function_graph (metric_density n mu) x (k%:R)%:E) ->
  nonnegative_sum Xs upper = (Q%:R)%:E ->
  (forall x, Xs x -> ((Nm (sigma x - sigma a))%:E <= h - (delta4 * r)%:E)%E) ->
  (forall rho, 0 < rho < 2 * r ->
    ((delta5 * omega * rho ^+ n)%:E <= mu (metric_closed_ball x1 rho))%E) ->
  (exists2 x, Xs x & N (x1 - x) <= lambda312 * r / 2) ->
  exists2 x2, Xs x2 & N ((x2 - x1) - Tm (x2 - x1)) <= L * N (Tm (x2 - x1)).
Proof.
move=> /andP [delta5_pos delta5_le1] M1 s_pos kappa_pos s_kappa kappa_L s0_pos kappa0_pos
  s0_kappa0 kappa0_delta4 lambda_lt1 property312 e1_312 mass_C mass_U sub_A pi_X nat_X sum_X
  height_X lower_x1 [x0 hx0 near_x0].
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have r2 : 0 < 2 * r by rewrite mulr_gt0.
have omega0 : 0 < omega := (euclidean_unit_ball_volumeE R n).2.
have C_X x : Xs x -> C x by move=> hx; have [] := sub_A x hx.
pose zeta := - Tm (x0 - a).
have shift_zeta x : Xs x -> x + zeta = shift x.
  move=> hx; have e : Tm (x - a) = Tm (x0 - a).
    have := menne_3_15_fibre_T (pi_X x0 x hx0 hx).
    rewrite [Tm (x - x0)]linearB [Tm (x - a)]linearB [Tm (x0 - a)]linearB /= => /eqP.
    by rewrite subr_eq0 => /eqP ->.
  by rewrite /zeta /menne_3_15_shift e.
have sub_U : menne_ball_union Xs (2 * r) `<=` U.
  by move=> y [z hz hy]; exact: menne_3_15_center_ball (C_X z hz) y hy.
have T_const x x' : Xs x -> Xs x' -> Tm x = Tm x'.
  move=> hx hx'; have := menne_3_15_fibre_T (pi_X x' x hx' hx).
  by rewrite [Tm (x - x')]linearB /= => /eqP; rewrite subr_eq0 => /eqP.
have zeta_d : N zeta <= r.
  have := (menne_3_15_shift_hypotheses projections (C_X x0 hx0)).1.
  by rewrite /menne_3_15_shift addrAC subrr add0r.
have zeta_T : Tm zeta = zeta.
  by rewrite /zeta linearN /= (menne_projection_idem projections).
have rM : r <= M * r by rewrite ler_peMl // ltW.
have rr : r + r <= 2 * r by rewrite mulr2n mulrDl mul1r.
have mass' x : Xs x -> (mu (metric_open_ball x (2 * r)) <= (M * omega * (2 * r) ^+ n)%:E)%E.
  move=> hx.
  have := menne_3_15_ball_mass r0 integral_V (C_X x hx) mass_U (le_trans ler01 M1).
  by [].
have upper_X x : Xs x -> (0 < upper x)%E.
  by move=> hx; have [k [k0 [-> _]]] := nat_X x hx; rewrite lte_fin ltr0n.
have good' x rho : Xs x -> 0 < rho < 2 * r ->
    menne_good_ball mu variation tilt epsilon312 x rho.
  move=> hx rho_range; have [Cx notBx] := sub_A x hx.
  have good := menne_3_15_A_good_balls Cx notBx (upper_X x hx) rho_range.
  have := menne_good_ball_mono integral_V e1_312 good.
  by [].
have cones : (mu (\bigcup_(x in Xs) menne_cone_part T s0 x (x + zeta)%R r) <=
    ((Q%:R + 1 - delta2) * omega * r ^+ n)%:E)%E.
  apply: le_trans mass_C; apply: (measure_mono measure_mu).
  move=> xi [x hx cone]; rewrite shift_zeta // in cone.
  have := menne_3_15_cone_in_C s0_pos kappa0_pos s0_kappa0 kappa0_delta4 (C_X x hx)
    (height_X x hx) cone.
  by case.
have [_ part2] := property312 U V Xs T r (2 * r) r zeta sub_U (ex_intro _ x0 hx0) T_const
  zeta_d zeta_T (ltW r0) r2 r0 rM rr integral_V bounded_V nat_X sum_X mass' good' cones.
have [dist hdist] := metric_set_distance_exists (ex_intro _ x0 hx0 : Xs !=set0).
have dist_le : dist x1 <= lambda312 * r / 2.
  apply: le_trans (metric_set_distance_lower hdist x1 hx0) _.
  by rewrite inner_metric_distanceE.
have lower rho : 0 < rho < delta5 * dist x1 ->
    ((delta5 * omega * rho ^+ n)%:E <= mu (metric_closed_ball x1 rho))%E.
  move=> /andP [rho0 rho_lt]; apply: lower_x1; rewrite rho0 /=.
  have dist0 : 0 < dist x1.
    by have := lt_trans rho0 rho_lt; rewrite pmulr_rgt0.
  have : delta5 * dist x1 <= dist x1 by rewrite ler_piMl // ltW.
  have : lambda312 * r < r by rewrite gtr_pMl.
  lra.
have [x2 hx2 flat2] := part2 x1 dist hdist dist_le lower.
exists x2 => //.
rewrite -(opprB x2 x1) linearN /= !inner_normN in flat2.
apply: le_trans (menne_cone_flat_bound s_pos kappa_pos s_kappa flat2) _.
by apply: ler_wpM2r; [exact: inner_norm_nonnegative | exact: kappa_L].
Qed.

Local Notation Y Q := (menne_3_15_Y mu pi A Q a r).
Local Notation f Q := (menne_3_15_f mu pi sigma A Q).

(** Source for [menne_3_15_4_first]: Menne (2010), Lemma 3.15(4), first
    and second assertions, p. 390, with the proof on pp. 394–395, for the
    set Y and the function f of Approximation315Function.v and
    λ_(4) = λ_{3.12}(n, δ_2, s_0)/4. Exact statement up to the changes
    described in the header. *)
Lemma menne_3_15_4_first (Q : nat) (gamma s s0 kappa kappa0 L M delta' delta2 delta3 delta4
    delta5 lambda312 epsilon epsilon34 epsilon311 epsilon311Q epsilon32 epsilon312 : R)
    (x1 : X) :
  0 < delta2 <= 1 -> 0 < delta3 -> 0 < delta5 <= 1 -> 1 <= M ->
  0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 -> kappa <= L ->
  0 < s0 -> 0 <= kappa0 -> s0 ^+ 2 * (1 + kappa0 ^+ 2) = 1 -> 2 * kappa0 <= delta4 ->
  2 * kappa <= delta4 -> 4 * kappa <= lambda312 / 4 -> lambda312 < 1 ->
  delta' <= delta5 -> delta' <= delta2 / 3 -> delta' <= delta3 / 2 ->
  menne_3_4_open_property m n gamma (1 - delta3 / 2) epsilon34 ->
  menne_3_11_open_property m n 1 M (delta3 / 2) s epsilon311 ->
  menne_3_11_open_property m n Q M (delta2 / 3) s epsilon311Q ->
  menne_3_2_open_property m n delta' s (Num.max M 2) epsilon32 ->
  menne_3_12_open_property m n Q delta5 delta2 s s0 M lambda312 epsilon312 ->
  0 < epsilon1 -> epsilon1 <= epsilon34 -> epsilon1 <= (2 * gamma)^-1 ->
  epsilon1 <= epsilon311 -> epsilon1 <= epsilon311Q -> epsilon1 <= epsilon312 ->
  0 <= epsilon -> epsilon <= epsilon32 ->
  (mu C <= ((Q%:R + 1 - delta2) * omega * r ^+ n)%:E)%E ->
  (mu (menne_cylinder T a r (h + (delta4 * r)%:E)%E `\`
      menne_cylinder T a r (h - (2 * delta4 * r)%:E)%E) <=
    ((1 - delta3) * omega * r ^+ n)%:E)%E ->
  (mu U <= (M * omega * r ^+ n)%:E)%E ->
  menne_3_15_H mu variation tilt C r epsilon delta5 x1 ->
  ((Nm (sigma (x1 - a)))%:E <= h - (delta4 * r)%:E)%E /\
  forall y, Y Q y -> metric_closed_ball (pi x1 : Xn) (lambda312 / 4 * r) y ->
    exists2 x2, A x2 /\ pi x2 = y &
      (exists k : nat, (0 < k)%N /\ partial_function_graph (metric_density n mu) x2 (k%:R)%:E) /\
      N ((x2 - x1) - Tm (x2 - x1)) <= L * N (Tm (x2 - x1)).
Proof.
move=> delta2_range delta3_pos delta5_range M1 s_pos kappa_pos s_kappa kappa_L s0_pos kappa0_pos
  s0_kappa0 kappa0_delta4 kappa_delta4 kappa_lambda lambda_lt1 d'5 d'2 d'3 property34
  property311 property311Q property32 property312 e1_pos e1_34 e1_gamma e1_311 e1_311Q e1_312
  epsilon0 epsilon_32 mass_C slab mass_U Hx1.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have height_x1 := menne_3_15_4_height delta3_pos M1 s_pos kappa_pos s_kappa kappa_delta4 d'5 d'3
  property32 epsilon0 epsilon_32 slab mass_U Hx1.
split; first by rewrite [sigma (x1 - a)]linearB.
move=> y Yy near_y.
pose Xs := menne_3_15_positive_fibre mu pi A y.
have sub_A : Xs `<=` A by move=> x [[Ax _] _].
have pi_X x x' : Xs x -> Xs x' -> pi x = pi x' by move=> [[_ ->] _] [[_ ->] _].
have nat_X x : Xs x -> exists k : nat,
    (0 < k)%N /\ partial_function_graph (metric_density n mu) x (k%:R)%:E.
  move=> [fx upper_x]; have [hu hg] := menne_3_15_Y_theta Yy fx.
  eexists; split; last exact: hg.
  by move: upper_x; rewrite hu lte_fin ltr0n.
have upper0 x : menne2012_fibre pi A y x -> (0 <= upper x)%E.
  by move=> fx; have [hu _] := menne_3_15_Y_theta Yy fx; rewrite hu lee_fin.
have sum_X : nonnegative_sum Xs upper = (Q%:R)%:E.
  have [_ [sum_y _]] := Yy.
  rewrite -sum_y (nonnegative_sum_split [set x | (0 < upper x)%E] upper0).
  rewrite (@nonnegative_sum_zero _ _ (_ `\` _)) ?adde0 // => x [hx /negP].
  by rewrite -leNgt => le0; apply/eqP; rewrite eq_le le0 upper0.
have height_X x : Xs x -> ((Nm (sigma x - sigma a))%:E <= h - (delta4 * r)%:E)%E.
  move=> [[Ax _] upper_x].
  have := menne_3_15_height projections r0 integral_V bounded_V delta3_pos M1 s_pos kappa_pos
    s_kappa kappa_delta4 property34 property311 e1_pos e1_34 e1_gamma e1_311 slab mass_U Ax
    (menne_upper_density_support measure_mu upper_x) upper_x.
  by [].
have mass_x1 := menne_3_15_H_cone_mass M1 d'5 property32 epsilon0 epsilon_32 mass_U Hx1.
have [x hx close] := menne_3_15_4_close delta2_range s_pos kappa_pos s_kappa kappa_delta4
  kappa_lambda d'2 M1 property311Q e1_311Q mass_C mass_U sub_A pi_X nat_X sum_X height_X Hx1.1
  height_x1 mass_x1.
have near : N (x1 - x) <= lambda312 * r / 2.
  apply: le_trans (menne_projection_norm_split (x1 - x)) _.
  have px : pi x = y by case: hx => [[_ ->]].
  have : Nn (pi (x1 - x)) <= lambda312 / 4 * r.
    move: near_y; rewrite /metric_closed_ball /= inner_metric_distanceE.
    by rewrite [pi (x1 - x)]linearB /= px.
  have : Nm (sigma (x1 - x)) <= lambda312 / 4 * r by rewrite [sigma (x1 - x)]linearB.
  lra.
have [_ [_ [_ lower]]] := Hx1.
have [x2 hx2 bound] := menne_3_15_4_point delta5_range M1 s_pos kappa_pos s_kappa kappa_L s0_pos
  kappa0_pos s0_kappa0 kappa0_delta4 lambda_lt1 property312 e1_312 mass_C mass_U sub_A pi_X nat_X
  sum_X height_X lower (ex_intro2 _ _ x hx near).
exists x2; first by case: hx2.
by split=> //; exact: nat_X.
Qed.

(** Source for [menne_3_15_4_graph]: Menne (2010), Lemma 3.15(4), last
    assertion, p. 390, with the proof on p. 395:
    (π × σ)(H ∩ π^{-1}(Y)) = graph_Q f, from the second assertion with
    y = π(x_1) and from A ∩ spt μ ∩ {x : θ^{*n}(μ, x) > 0} ⊆ H. Exact
    statement given the second assertion. *)
Lemma menne_3_15_4_graph (Q : nat) (gamma epsilon delta5 L lambda : R) :
  menne2009_2_5_statement R -> (0 < n)%N -> 0 < gamma ->
  menne_3_3_isoperimetric_property n m gamma ->
  0 < epsilon1 -> epsilon1 <= epsilon -> epsilon1 <= (2 * gamma)^-1 ->
  delta5 <= ((2 * gamma * n%:R)^-1) ^+ n / omega -> 0 <= lambda ->
  (forall x1, menne_3_15_H mu variation tilt C r epsilon delta5 x1 ->
    forall y, Y Q y -> metric_closed_ball (pi x1 : Xn) (lambda * r) y ->
    exists2 x2, A x2 /\ pi x2 = y &
      (exists k : nat, (0 < k)%N /\ partial_function_graph (metric_density n mu) x2 (k%:R)%:E) /\
      N ((x2 - x1) - Tm (x2 - x1)) <= L * N (Tm (x2 - x1))) ->
  [set (pi x, sigma x) |
      x in menne_3_15_H mu variation tilt C r epsilon delta5 `&` pi @^-1` Y Q] =
    menne_qvalued_graph (Y Q) (f Q).
Proof.
move=> h25 n0 gamma0 iso e1_pos e1_le e1_gamma delta5_le lambda0 point.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
apply/seteqP; split=> [_ [x [Hx Yx] <-]|[y v] [/= Yy spt_v]].
  have near : metric_closed_ball (pi x : Xn) (lambda * r) (pi x).
    rewrite /metric_closed_ball /= inner_metric_distanceE subrr inner_norm0.
    by rewrite mulr_ge0 // ltW.
  have [x2 [Ax2 px2] [[k [k0 dens]] bound]] := point x Hx (pi x) Yx near.
  have eq : x2 = x.
    apply: (menne_fibre_injective projections) => //.
    have [hT hperp _] := menne_projection_norms projections (x2 - x).
    move: bound; rewrite hperp hT [pi (x2 - x)]linearB /= px2 subrr inner_norm0 mulr0 => le0.
    have : Nm (sigma (x2 - x)) == 0 by rewrite eq_le le0 inner_norm_nonnegative.
    by rewrite inner_norm_eq0 [sigma (x2 - x)]linearB /= subr_eq0 => /eqP.
  rewrite eq in Ax2 dens.
  have fx : menne2012_fibre pi A (pi x) x by [].
  have [hu _] := menne_3_15_Y_theta Yx fx.
  split=> //=; rewrite /menne_qpoint_support /= (menne_3_15_f_at projections Yx fx).
  have [hk _] := dens.
  have : ((menne_3_15_theta mu x)%:R)%:E = (k%:R)%:E :> \bar R by rewrite -hu -hk.
  by case=> /eqP; rewrite eqr_nat => /eqP ->.
have [x [Ax px] sx] := menne_3_15_f_support Yy spt_v.
have fx : menne2012_fibre pi A y x by [].
have [hu _] := menne_3_15_Y_theta Yy fx.
have upper_x : (0 < upper x)%E.
  move: spt_v; rewrite /menne_qpoint_support /= -sx (menne_3_15_f_at projections Yy fx) => t0.
  by rewrite hu lte_fin ltr0n.
have [Cx notBx] := Ax.
have Hx := menne_3_15_A_in_H integral_V bounded_V h25 n0 r0 gamma0 iso e1_pos e1_le e1_gamma
  delta5_le Cx notBx upper_x (menne_upper_density_support measure_mu upper_x).
by exists x; [split=> //; rewrite /preimage /= px | rewrite px sx].
Qed.

End ApproximationGraph.
