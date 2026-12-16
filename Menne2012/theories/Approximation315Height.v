(** Menne (2010), proof of Lemma 3.15(1)(2), pp. 391–392: the basic
    properties of A = C(T, a, r, h) ∖ B and the counting assertion.

    Menne assumes a = 0 and r = 1. Here a and r are general; the map
    T^⊥|X of the proof becomes f(x) = x − T(x − a)
    ([menne_3_15_shift]), with π(f(x)) = π(a), σ(f(x)) = σ(x) and
    f(x) − x ∈ T, |f(x) − x| ≤ r for x ∈ C(T, a, r, h).

    Cone geometry ([menne_cone_sigma_bound]): if s^2 (1 + κ^2) = 1 and
    |T(z)| > s|z|, then |σ(z)| < κ|π(z)|. The paper writes κ = (s^{-2} − 1)^{1/2};
    the condition 2(s^{-2} − 1)^{1/2} ≤ δ_4 of the choice of constants becomes
    2κ ≤ δ_4 (with s ≥ s_0).

    Lemma 3.11 is stated for a varifold in ⋃_{x ∈ X} B_r(x). The proof of 3.15
    applies it to the restriction of μ to that open subset of U
    ([menne_3_11_open], from [menne_3_11_statement] and the restriction
    package [menne_open_restrict_package]).

    The height bound ([menne_3_15_height]) is the third basic property
    σ(A ∩ spt μ) ⊆ B̄_{h−δ_4 r}(σ(a)), proved as in the paper by Lemma 3.11 with
    Q, δ, X, d, r, t, f replaced by 1, δ_3/2, {x}, r, 2r, r, f against the
    hypothesis on C(T, a, r, h + δ_4 r) ∖ C(T, a, r, h − 2δ_4 r). The counting
    assertion ([menne_3_15_counting]) is the assertion of the paper: if
    X ⊆ A ∩ spt μ, θ^n(μ, x) ∈ N ∪ {0} for x ∈ X and |T(x_2 − x_1)| ≤ s|x_2 − x_1|
    for x_1, x_2 ∈ X, then Σ_{x ∈ X} θ^n(μ, x) ≤ Q; it uses Lemma 3.11 with Q, δ,
    d, r, t, f replaced by Q + 1, δ_2/2, r, 2r, r, f.

    Divergence (as in the corrected statement, ApproximationStatement.v): the
    first basic property θ_*^n(μ, x) ≥ δ_3/2 holds at the points of A ∩ spt μ
    with θ^{*n}(μ, x) > 0, so the height bound is proved for those points. In
    the counting assertion the points with θ^n(μ, x) = 0 contribute nothing;
    Lemma 3.11 is applied to X ∩ {x : θ^{*n}(μ, x) > 0}. The conditions on ε
    used are explicit hypotheses: ε_1 ≤ ε_{3.4}(m, n, 1 − δ_3/2) and
    ε_1 ≤ (2γ)^{-1} (through [menne_3_15_A_density]),
    ε_1 ≤ ε_{3.11}(m, n, 1, M, δ_3/2, s) and ε_1 ≤ ε_{3.11}(m, n, Q + 1, M, δ_2/2, s). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions
  reals constructive_ereal topology.
From mathcomp Require Import lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities Hom HomInner MetricSubsetBackground MetricClosedBalls CoveringFamilyUP
  MeasureUP MeasureBasic MeasureSupport MetricDensities PositiveRadiusLimits
  PositiveRadiusEventualCongruence PartialFunctionUP NonnegativeSum NonnegativeSumSupport
  NonnegativeSumRestriction ExtendedPositivePower EuclideanBallVolume ExtendedRealBounds.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement AllardLocalVarifoldOpenRestriction
  AllardLocalIntegralDensity.
From Menne2010 Require Import MultilayerStatements DensityLowerBoundStatement
  ApproximationStatement ApproximationPreliminaries.
From Menne2012 Require Import ProjectionPairGeometry Approximation315Balls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConeGeometry.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation N := (inner_norm P).
Local Notation Nn := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Nm := (inner_norm (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R (n + m) n).
Variables (T : G) (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
Local Notation Tm := (set_val T : Hom E E).
Hypothesis projections : menne_3_14_projections T pi sigma.

(** Source for [menne_projection_idem]: Menne (2010), 3.14, p. 389: T ∘ T = T
    for T = im π^*. Supporting lemma. *)
Lemma menne_projection_idem z : Tm (Tm z) = Tm z.
Proof.
have [pis [sigmas [[pis_orth pis_adj] [sigmas_orth sigmas_adj] T_range p_sigmas]]] :=
  projections.
have [hT _] := menne_projection_pair_T pis_orth pis_adj sigmas_orth sigmas_adj T_range
  p_sigmas z.
by apply/T_range; rewrite hT; exists (pi z).
Qed.

(** Source for [menne_projection_T_parts]: Menne (2010), 3.14, p. 389:
    π ∘ T = π and σ ∘ T = 0. Supporting lemma. *)
Lemma menne_projection_T_parts z : pi (Tm z) = pi z /\ sigma (Tm z) = 0.
Proof.
have [_ hperp _] := menne_projection_norms projections (Tm z).
have [hT' _ _] := menne_projection_norms projections (z - Tm z).
rewrite menne_projection_idem subrr inner_norm0 in hperp.
rewrite linearB /= menne_projection_idem subrr inner_norm0 in hT'.
split; last by apply/eqP; rewrite -(inner_norm_eq0 (@euclidean_inner_productP R m)) -hperp.
apply/eqP; rewrite eq_sym -subr_eq0 -linearB /=.
by rewrite -(inner_norm_eq0 (@euclidean_inner_productP R n)) -hT'.
Qed.

(** Source for [menne_cone_sigma_bound]: Menne (2010), proof of Lemma
    3.15(1)(2), p. 391: if |T(ξ − x)| > s|ξ − x| then
    |σ(ξ) − σ(x)| < (s^{-2} − 1)^{1/2} |π(ξ) − π(x)|, with κ = (s^{-2} − 1)^{1/2}
    given by s^2 (1 + κ^2) = 1. Proof step. *)
Lemma menne_cone_sigma_bound (s kappa : R) (z : E) :
  0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 ->
  s * N z < N (Tm z) -> Nm (sigma z) < kappa * Nn (pi z).
Proof.
move=> s0 kappa0 s_kappa cone.
have [hT _ hz] := menne_projection_norms projections z.
rewrite hT in cone.
have a0 := inner_norm_nonnegative (@euclidean_inner_productP R n) (pi z).
have b0 := inner_norm_nonnegative (@euclidean_inner_productP R m) (sigma z).
have c0 := inner_norm_nonnegative P z.
set a := Nn (pi z) in cone a0 hz *; set b := Nm (sigma z) in b0 hz *.
set c := N z in cone c0 hz.
have sc0 : 0 <= s * c by rewrite mulr_ge0 // ltW.
have h1 : (s * c) ^+ 2 < a ^+ 2 by nra.
have h2 : s ^+ 2 * (a ^+ 2 + b ^+ 2) < a ^+ 2 by rewrite -hz -exprMn.
have h3 : a ^+ 2 + b ^+ 2 < (1 + kappa ^+ 2) * a ^+ 2.
  have k1 : 0 < 1 + kappa ^+ 2 by rewrite ltr_pwDl // sqr_ge0.
  by move: h2; rewrite -(ltr_pM2l k1) mulrA (mulrC (1 + _)) s_kappa mul1r.
have h4 : b ^+ 2 < (kappa * a) ^+ 2 by rewrite exprMn; lra.
have ka0 : 0 <= kappa * a by rewrite mulr_ge0.
by rewrite -(ltr_pXn2r (_ : (0 < 2)%N)) ?nnegrE.
Qed.

End ConeGeometry.

Section LocalDensityLimits.
Variables (R : realType) (X : metricType R).

(** Source for [menne_local_density_limits]: Federer 2.10.19, p. 181: the
    upper and lower densities of two measures at x agree when the measures
    agree on the subsets of an open neighbourhood of x. Supporting lemma. *)
Lemma menne_local_density_limits (k : nat) (mu nu : set X -> \bar R) (W : set X) (x : X) :
  open W -> W x -> (forall A, A `<=` W -> mu A = nu A) ->
  upper_metric_density k mu x = upper_metric_density k nu x /\
  lower_metric_density k mu x = lower_metric_density k nu x.
Proof.
move=> open_W in_W agree.
have [e e0 outside] := (metricType_numDomainType.nbhs_mdistP x W).1
  (open_nbhs_nbhs (conj open_W in_W)).
have ratios t : 0 < t < e -> metric_ball_density k mu x t = metric_ball_density k nu x t.
  move=> /andP [_ te].
  rewrite /metric_ball_density (agree (@metric_closed_ball R X x t)) //.
  by move=> y hy; exact: outside y (le_lt_trans hy te).
exact: positive_radius_limits_eventual_congr e0 ratios.
Qed.

End LocalDensityLimits.

Section OpenRestrictionPackage.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R (n + m))).
Local Notation GB := (grassmann_bundle R (n + m) n).
Local Notation G := (projection_grassmann R (n + m) n).
Local Notation L W := (@metric_subset R GB (@grassmann_bundle_point R (n + m) n @^-1` W)).
Variables (U W : set X) (V : set (L U) -> \bar R).
Hypotheses (integral_V : is_local_integral_varifold V) (sub_W : W `<=` U) (open_W : open W).
Local Notation mu := (local_varifold_weight V).
Local Notation V' := (@allard_local_open_restrict R (n + m) n U W V).
Local Notation mu' := (local_varifold_weight V').

(** Source for [menne_open_restrict_package]: Allard 3.1, 3.5 and 4.2;
    Menne (2010), p. 370: for an open W ⊆ U, V⌞G_n(W) is an integral
    varifold in W with the weight, first variation, tilt measures, support
    and densities of V on W. Supporting lemma. *)
Lemma menne_open_restrict_package :
  [/\ is_local_integral_varifold V',
    menne_locally_bounded_variation V -> menne_locally_bounded_variation V',
    forall S, S `<=` W -> mu' S = mu S,
    forall S, S `<=` W ->
      @allard_local_total_first_variation R (n + m) n W V' S =
        @allard_local_total_first_variation R (n + m) n U V S &
    [/\ forall T S, S `<=` W -> menne_local_tilt T V' S = menne_local_tilt T V S,
      forall y, W y -> measure_support mu' y <-> measure_support mu y &
      forall y, W y -> upper_metric_density n mu' y = upper_metric_density n mu y /\
        lower_metric_density n mu' y = lower_metric_density n mu y]].
Proof.
have weight' S : S `<=` W -> mu' S = mu S.
  by move=> sub_S; exact: allard_local_open_restrict_weight_agree.
have integral' := allard_local_open_restrict_integral sub_W open_W integral_V.
split=> //.
- by move=> bounded; exact: (menne_open_restrict_bounded_variation sub_W open_W integral_V.1
    bounded).
- by move=> S sub_S; exact: (allard_local_open_restrict_variation sub_W open_W integral_V.1
    sub_S).
split.
- by move=> T S sub_S; exact: (menne_open_restrict_tilt open_W T integral_V.1 sub_S).
- by move=> y hy; exact: (menne_open_restrict_support open_W integral_V.1 hy).
- by move=> y hy; exact: menne_local_density_limits open_W hy weight'.
Qed.

End OpenRestrictionPackage.

Section OpenForm311.
Variable R : realType.
Local Notation E n m := (R_n R (n + m)).
Local Notation X n m := (inner_metric_space (@euclidean_inner_productP R (n + m))).
Local Notation G n m := (projection_grassmann R (n + m) n).
Local Notation L n m W :=
  (@metric_subset R (grassmann_bundle R (n + m) n)
    (@grassmann_bundle_point R (n + m) n @^-1` W)).
Local Notation N n m := (inner_norm (@euclidean_inner_productP R (n + m))).
Local Notation omega n := (euclidean_unit_ball_volume R n).

(** Source for [menne_3_11_open_property]: Menne (2010), Lemma 3.11,
    p. 384: the conclusion of 3.11 for the number ε, for a varifold V in an
    open set U ⊇ ⋃_{x ∈ X} B_r(x). Definition. *)
Definition menne_3_11_open_property (m n Q : nat) (M delta s epsilon : R) : Prop :=
  forall (U : set (X n m)) (V : set (L n m U) -> \bar R) (Xs : set (X n m)) (T : G n m)
      (d r t : R) (f : E n m -> E n m),
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R (n + m) n U V in
    let tilt := menne_local_tilt T V in
    let Tm := (set_val T : Hom (E n m) (E n m)) in
    menne_ball_union Xs r `<=` U ->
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

(** Source for [menne_3_11_open]: Menne (2010), Lemma 3.11, p. 384, for a
    varifold V in U ⊇ ⋃_{x ∈ X} B_r(x): applied to V⌞G_n(⋃_{x ∈ X} B_r(x)).
    Consequence of [menne_3_11_statement]. *)
Theorem menne_3_11_open : menne_3_11_statement R ->
  forall (m n Q : nat) (M delta s : R),
    (0 < m)%N -> (0 < n)%N -> (0 < Q)%N -> 0 <= M -> 0 < delta -> 0 <= s < 1 ->
  exists2 epsilon : R, 0 < epsilon & menne_3_11_open_property m n Q M delta s epsilon.
Proof.
move=> h311 m n Q M delta s m0 n0 Q0 M0 delta0 s01.
have [epsilon [epsilon0 property]] := h311 m n Q M delta s m0 n0 Q0 M0 delta0 s01.
exists epsilon=> // U V Xs T d r t f mu variation tilt Tm sub_U hX hf hfx d0 r0 t0 dM dtr
  integral_V bounded_V sum_lower mass good.
pose W := menne_ball_union Xs r.
have open_W : open W by exact: menne_ball_union_is_open.
have [integral' bounded' weight' variation' [tilt' support' densities']] :=
  menne_open_restrict_package integral_V sub_U open_W.
have center x : Xs x -> W x by move=> hx; exists x=> //; rewrite /metric_open_ball /= mdistxx.
have ball_W x rho : Xs x -> rho <= r -> metric_closed_ball x rho `<=` W -> True by [].
have closed_W x rho : Xs x -> rho < r -> metric_closed_ball x rho `<=` W.
  by move=> hx rho_r y hy; exists x=> //; exact: le_lt_trans hy rho_r.
have open_ball_W x : Xs x -> metric_open_ball x r `<=` W by move=> hx y hy; exists x.
have cones_W : \bigcup_(x in Xs) menne_cone_part T s x (f x) t `<=` W.
  move=> y [x hx [hy _]]; exists x=> //; rewrite /metric_open_ball /=.
  have [fx_d _] := hfx x hx.
  have := metric_triangle x (f x) y; rewrite (inner_metric_distanceE x (f x)).
  move=> tri; apply: le_lt_trans tri _.
  by rewrite -inner_normN opprB; lra.
rewrite /mu -(weight' _ cones_W).
apply: (property Xs T d r t f _ hX hf hfx)=> //.
- exact: bounded' bounded_V.
- apply: le_trans sum_lower _; rewrite le_eqVlt; apply/orP; left; apply/eqP.
  by apply: nonnegative_sum_ext=> x hx; rewrite (densities' x (center x hx)).2.
- move=> x hx /(support' x (center x hx)) spt_x.
  rewrite weight'; last exact: open_ball_W.
  exact: mass x hx spt_x.
- move=> x rho hx /(support' x (center x hx)) spt_x /[dup] rho_range /andP [_ rho_r].
  have sub := closed_W x rho hx rho_r.
  rewrite /menne_good_ball weight' // variation' // tilt' //.
  exact: good.
Qed.

End OpenForm311.

Section UpperDensitySupport.
Variables (R : realType) (X : metricType R) (k : nat).

(** Source for [menne_upper_density_support]: Federer 2.2.1 and 2.10.19,
    pp. 60 and 181: a point of positive upper density belongs to the
    support. Supporting lemma. *)
Lemma menne_upper_density_support (mu : set X -> \bar R) (x : X) :
  is_measure mu -> (0 < upper_metric_density k mu x)%E -> measure_support mu x.
Proof.
move=> measure_mu upper_x; apply: contrapT=> not_spt.
move: not_spt; rewrite measure_support_formula /= => /contrapT [W [open_W null_W] Wx].
have [e e0 outside] := (metricType_numDomainType.nbhs_mdistP x W).1
  (open_nbhs_nbhs (conj open_W Wx)).
have : (upper_metric_density k mu x <= 0)%E.
  apply: le_trans (positive_radius_upper_le_level _ e0) _.
  apply: extended_real_sup_least=> _ [t [/andP [t0 te] ->]].
  rewrite /metric_ball_density.
  have -> : mu (metric_closed_ball x t) = 0%E.
    apply/eqP; rewrite eq_le measure_nonnegative // andbT -null_W.
    by apply: measure_mono=> // y hy; exact: outside y (le_lt_trans hy te).
  by rewrite mul0e.
by rewrite leNgt upper_x.
Qed.

End UpperDensitySupport.

Section ExtendedCases.
Variable R : realType.

(** Source for [menne_extended_cases]: an extended real number is real,
    +∞ or −∞. Supporting lemma. *)
Lemma menne_extended_cases (h : \bar R) :
  (exists h', h = h'%:E) \/ h = +oo%E \/ h = -oo%E.
Proof. by case: h=> [h'| |]; [left; exists h' | right; left | right; right]. Qed.

(** Source for [menne_finite_sum_nat]: a finite sum of natural numbers is
    a natural number. Supporting lemma. *)
Lemma menne_finite_sum_nat (I : choiceType) (F : {fset I}) (g : I -> \bar R) :
  (forall x, x \in F -> exists k : nat, g x = (k%:R)%:E) ->
  exists j : nat, (\sum_(x <- F) g x)%E = (j%:R)%:E.
Proof.
move=> nat_g; rewrite big_seq; elim/big_rec: _ => [|x e hx [j ->]]; first by exists 0%N.
by have [k ->] := nat_g x hx; exists (k + j)%N; rewrite natrD EFinD.
Qed.

End ExtendedCases.

Section ApproximationHeight.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n + m)).
Local Notation P := (@euclidean_inner_productP R (n + m)).
Local Notation X := (inner_metric_space P).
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

(** Source for [menne_3_15_shift]: Menne (2010), proof of Lemma 3.15(1)(2),
    p. 391: the map T^⊥|X of the paper (a = 0), here f(x) = x − T(x − a).
    Definition. *)
Definition menne_3_15_shift (x : E) : E := x - Tm (x - a).

(** Source for [menne_3_15_shift_parts]: π(f(x)) = π(a), σ(f(x)) = σ(x),
    f(x) − x = −T(x − a) ∈ T. Supporting lemma. *)
Lemma menne_3_15_shift_parts (x : E) :
  [/\ pi (menne_3_15_shift x) = pi a, sigma (menne_3_15_shift x) = sigma x,
    menne_3_15_shift x - x = - Tm (x - a) &
    Tm (menne_3_15_shift x - x) = menne_3_15_shift x - x].
Proof.
have [pT sT] := menne_projection_T_parts projections (x - a).
have diff : menne_3_15_shift x - x = - Tm (x - a) by rewrite /menne_3_15_shift addrAC subrr add0r.
split=> //.
- by rewrite /menne_3_15_shift linearB /= pT linearB /= opprB addrC subrK.
- by rewrite /menne_3_15_shift linearB /= sT subr0.
- by rewrite diff linearN /= (menne_projection_idem projections).
Qed.

(** Source for [menne_3_15_shift_diff]: T(f(y) − f(x)) = 0, so the second
    hypothesis of Lemma 3.11 on f holds. Supporting lemma. *)
Lemma menne_3_15_shift_diff (x y : E) :
  Tm (menne_3_15_shift y - menne_3_15_shift x) = 0.
Proof.
have -> : menne_3_15_shift y - menne_3_15_shift x = (y - x) - Tm (y - x).
  rewrite /menne_3_15_shift [Tm (y - a)]linearB [Tm (x - a)]linearB /= [Tm (y - x)]linearB /=.
  by rewrite !opprB; rewrite addrACA -!addrA; congr (_ + _); rewrite !addrA addrAC; congr (_ + _);
    rewrite addrC !addrA subrK addrC.
by rewrite linearB /= (menne_projection_idem projections) subrr.
Qed.

(** Source for [menne_3_15_cone_box]: Menne (2010), proof of Lemma
    3.15(1)(2), p. 391: for x ∈ C(T, a, r, h) and ξ ∈ B_r(f(x)) with
    |T(ξ − x)| > s|ξ − x|, |π(ξ − a)| ≤ r and |σ(ξ) − σ(x)| ≤ 2κr. Proof step. *)
Lemma menne_3_15_cone_box (s kappa : R) (x xi : X) :
  0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 -> C x ->
  menne_cone_part T s x (menne_3_15_shift x) r xi ->
  Nn (pi (xi - a)) <= r /\ Nm (sigma xi - sigma x) <= 2 * kappa * r.
Proof.
move=> s0 kappa0 s_kappa /(menne_cylinder_projections projections) [px _] [dist cone].
have [hpa _ _ _] := menne_3_15_shift_parts x.
have pxi : Nn (pi (xi - a)) <= r.
  have -> : pi (xi - a) = pi (xi - menne_3_15_shift x).
    by rewrite [LHS]linearB /= -hpa -linearB.
  apply: le_trans (menne_projection_contract projections _).1 _.
  by move: dist; rewrite inner_metric_distanceE -inner_normN opprB => /ltW.
split=> //.
have := menne_cone_sigma_bound projections s0 kappa0 s_kappa cone.
rewrite linearB /= => sigma_bound; apply: le_trans (ltW sigma_bound) _.
have tri : Nn (pi (xi - x)) <= Nn (pi (xi - a)) + Nn (pi (x - a)).
  have -> : xi - x = (xi - a) + - (x - a) by rewrite opprB addrA subrK.
  rewrite linearD linearN /=.
  by apply: le_trans (inner_norm_triangle _ _ _) _; rewrite inner_normN.
apply: le_trans (ler_wpM2l kappa0 tri) _; nra.
Qed.

Variables (V : set (L U) -> \bar R) (epsilon1 : R).
Hypotheses (integral_V : is_local_integral_varifold V)
  (bounded_V : menne_locally_bounded_variation V).
Local Notation mu := (local_varifold_weight V).
Local Notation variation := (@allard_local_total_first_variation R (n + m) n U V).
Local Notation tilt := (menne_local_tilt T V).
Local Notation B := (menne_3_15_bad_set mu variation tilt C r epsilon1).
Local Notation A := (C `\` B).

(** Source for [menne_good_ball_mono]: the smallness conditions for ε
    imply those for ε' ≥ ε. Supporting lemma. *)
Lemma menne_good_ball_mono (epsilon epsilon' : R) (x : X) (rho : R) :
  epsilon <= epsilon' -> menne_good_ball mu variation tilt epsilon x rho ->
  menne_good_ball mu variation tilt epsilon' x rho.
Proof.
move=> e_le [small_var small_tilt]; split.
  apply: le_trans small_var _; apply: lee_wpmul2r; last by rewrite lee_fin.
  exact: extended_positive_power_nonnegative.
apply: le_trans small_tilt _; apply: lee_wpmul2r; last by rewrite lee_fin.
exact: measure_nonnegative (local_varifold_weight_is_measure integral_V.1) _.
Qed.

(** Source for [menne_3_15_shift_hypotheses]: f(x) − x ∈ B̄_r(0) ∩ T for
    x ∈ C(T, a, r, h), the hypothesis on f of Lemma 3.11 with d = r.
    Supporting lemma. *)
Lemma menne_3_15_shift_hypotheses (x : X) :
  C x -> N (menne_3_15_shift x - x) <= r /\
    Tm (menne_3_15_shift x - x) = menne_3_15_shift x - x.
Proof.
move=> [Tx _]; have [_ _ diff idem] := menne_3_15_shift_parts x.
by rewrite idem diff inner_normN.
Qed.

(** Source for [menne_3_15_ball_mass]: μ(B_{2r}(x)) ≤ μ(U) ≤ M ω_n r^n ≤
    M ω_n (2r)^n for x ∈ C(T, a, r, h), the mass hypothesis of Lemma 3.11
    with r replaced by 2r. Supporting lemma. *)
Lemma menne_3_15_ball_mass (M : R) (x : X) :
  C x -> (mu U <= (M * omega * r ^+ n)%:E)%E -> 0 <= M ->
  (mu (metric_open_ball x (2 * r)) <= (M * omega * (2 * r) ^+ n)%:E)%E.
Proof.
move=> Cx mass_U M0.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
apply: le_trans (measure_mono measure_mu (menne_3_15_center_ball Cx)) _.
apply: le_trans mass_U _; rewrite lee_fin.
have omega0 : 0 < omega := (euclidean_unit_ball_volumeE R n).2.
apply: ler_wpM2l; first by rewrite mulr_ge0 // ltW.
rewrite exprMn; apply: ler_peMl; first by rewrite exprn_ge0 // ltW.
by apply: exprn_ege1; lra.
Qed.

(** Source for [menne_3_15_height_of_cone_mass]: Menne (2010), proof of
    Lemma 3.15(1)(2) and (4), pp. 391–395: if x ∈ C(T, a, r, h) and
    μ({ξ ∈ B_r(f(x)) : |T(ξ − x)| > s|ξ − x|}) ≥ (1 − δ_3/2) ω_n r^n, then
    h − δ_4 r < |σ(x − a)| ≤ h “would be incompatible with”
    μ(C(T, a, r, h + δ_4 r) ∖ C(T, a, r, h − 2δ_4 r)) ≤ (1 − δ_3) ω_n r^n.
    Proof step. *)
Lemma menne_3_15_height_of_cone_mass (s kappa delta3 delta4 : R) (x : X) :
  0 < delta3 -> 0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 ->
  2 * kappa <= delta4 ->
  (mu (menne_cylinder T a r (h + (delta4 * r)%:E)%E `\`
      menne_cylinder T a r (h - (2 * delta4 * r)%:E)%E) <=
    ((1 - delta3) * omega * r ^+ n)%:E)%E ->
  C x ->
  (((1 - delta3 / 2) * omega * r ^+ n)%:E <=
    mu (menne_cone_part T s x (menne_3_15_shift x) r))%E ->
  ((Nm (sigma x - sigma a))%:E <= h - (delta4 * r)%:E)%E.
Proof.
move=> delta3_pos s0 kappa0 s_kappa kappa_delta4 slab Cx cone_mass.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have omega0 : 0 < omega := (euclidean_unit_ball_volumeE R n).2.
have [[h' h_eq]|[h_eq|h_eq]] := menne_extended_cases h; last 2 first.
- by rewrite h_eq /= leey.
- by move: Cx=> [_]; rewrite h_eq leeNy_eq.
move: (Cx)=> /(menne_cylinder_projections projections) [px hx].
rewrite h_eq lee_fin in hx; rewrite h_eq -EFinB lee_fin leNgt; apply/negP=> far.
have sub : menne_cone_part T s x (menne_3_15_shift x) r `<=`
    menne_cylinder T a r (h + (delta4 * r)%:E)%E `\`
      menne_cylinder T a r (h - (2 * delta4 * r)%:E)%E.
  move=> xi cone.
  have [pxi sxi] := menne_3_15_cone_box s0 kappa0 s_kappa Cx cone.
  have close : Nm (sigma xi - sigma x) <= delta4 * r.
    exact: le_trans sxi (ler_wpM2r (ltW r0) kappa_delta4).
  have split_xi : sigma (xi - a) = (sigma xi - sigma x) + sigma (x - a).
    by rewrite !linearB /= addrA subrK.
  have up : Nm (sigma (xi - a)) <= Nm (sigma xi - sigma x) + Nm (sigma (x - a)).
    by rewrite split_xi; exact: inner_norm_triangle.
  have down : Nm (sigma (x - a)) <= Nm (sigma xi - sigma x) + Nm (sigma (xi - a)).
    have -> : sigma (x - a) = - (sigma xi - sigma x) + sigma (xi - a).
      by rewrite split_xi addKr.
    by apply: le_trans (inner_norm_triangle _ _ _) _; rewrite inner_normN.
  have far' : h' - delta4 * r < Nm (sigma (x - a)) by rewrite linearB.
  rewrite h_eq.
  split.
    by apply/(menne_cylinder_projections projections); split=> //; rewrite -EFinD lee_fin; lra.
  move=> /(menne_cylinder_projections projections) [_]; rewrite -EFinB lee_fin; lra.
have := le_trans cone_mass (le_trans (measure_mono measure_mu sub) slab).
rewrite lee_fin.
have : 0 < omega * r ^+ n by rewrite mulr_gt0 // exprn_gt0.
by nra.
Qed.


(** Source for [menne_3_15_height]: Menne (2010), proof of Lemma
    3.15(1)(2), pp. 391–392: σ(A ∩ spt μ) ⊆ B̄_{h−δ_4 r}(σ(a)), the third basic
    property of A, at the points with θ^{*n}(μ, x) > 0 (see the header).
    Proof step. *)
Lemma menne_3_15_height (gamma s kappa delta3 delta4 M epsilon34 epsilon311 : R) (x : X) :
  0 < delta3 -> 1 <= M -> 0 < s -> 0 <= kappa -> s ^+ 2 * (1 + kappa ^+ 2) = 1 ->
  2 * kappa <= delta4 ->
  menne_3_4_open_property m n gamma (1 - delta3 / 2) epsilon34 ->
  menne_3_11_open_property m n 1 M (delta3 / 2) s epsilon311 ->
  0 < epsilon1 -> epsilon1 <= epsilon34 -> epsilon1 <= (2 * gamma)^-1 ->
  epsilon1 <= epsilon311 ->
  (mu (menne_cylinder T a r (h + (delta4 * r)%:E)%E `\`
      menne_cylinder T a r (h - (2 * delta4 * r)%:E)%E) <=
    ((1 - delta3) * omega * r ^+ n)%:E)%E ->
  (mu U <= (M * omega * r ^+ n)%:E)%E ->
  A x -> measure_support mu x -> (0 < upper_metric_density n mu x)%E ->
  ((Nm (sigma x - sigma a))%:E <= h - (delta4 * r)%:E)%E.
Proof.
move=> delta3_pos M1 s0 kappa0 s_kappa kappa_delta4 property34 property311 e1_pos e1_34 e1_gamma
  e1_311 slab mass_U [Cx notB] spt_x upper_x.
have [_ lower_x] := menne_3_15_A_density integral_V bounded_V r0 property34 e1_pos e1_34
  e1_gamma Cx notB upper_x spt_x.
have r2 : 0 < 2 * r by rewrite mulr_gt0.
have cone_mass : (((1%:R - delta3 / 2) * omega * r ^+ n)%:E <=
    mu (\bigcup_(y in [set x]) menne_cone_part T s y (menne_3_15_shift y) r))%E.
  apply: (property311 _ V [set x] T r (2 * r) r)=> //.
  - by move=> y [z -> hy]; exact: menne_3_15_center_ball Cx y hy.
  - by move=> y z -> ->; rewrite subrr linear0 inner_norm0 mulr0.
  - by move=> y z -> ->; rewrite subrr linear0 inner_norm0 mulr0.
  - by move=> y ->; exact: menne_3_15_shift_hypotheses.
  - exact: ltW.
  - by rewrite ler_peMl // ltW.
  - by rewrite mulr2n mulrDl mul1r.
  - rewrite nonnegative_sum_singleton; last first.
      by apply: le_trans lower_x; rewrite lee_fin; lra.
    by apply: le_trans lower_x; rewrite lee_fin; lra.
  - by move=> y -> _; apply: menne_3_15_ball_mass=> //; lra.
  - move=> y rho -> _ rho_range; apply: menne_good_ball_mono e1_311 _.
    exact: menne_3_15_A_good_balls Cx notB upper_x rho rho_range.
rewrite bigcup_set1 mulr1n in cone_mass.
exact: menne_3_15_height_of_cone_mass delta3_pos s0 kappa0 s_kappa kappa_delta4 slab Cx cone_mass.
Qed.

(** Source for [menne_3_15_counting]: Menne (2010), proof of Lemma
    3.15(1)(2), p. 392: “If X ⊂ A ∩ spt μ, θ^n(μ, x) ∈ N_0 for x ∈ X, and
    s^{-1}|T(x_2 − x_1)| ≤ |x_2 − x_1| whenever x_1, x_2 ∈ X, then
    Σ_{x ∈ X} θ^n(μ, x) ≤ Q.” The hypothesis X ⊆ spt μ is not needed: the
    points of positive density lie in spt μ. Proof step. *)
Lemma menne_3_15_counting (Q : nat)
    (gamma s kappa delta2 delta3 delta4 M epsilon34 epsilon311a epsilon311b : R) (Xs : set X) :
  0 < delta2 <= 1 -> 0 < delta3 -> 1 <= M -> 0 < s -> 0 <= kappa ->
  s ^+ 2 * (1 + kappa ^+ 2) = 1 -> 2 * kappa <= delta4 ->
  menne_3_4_open_property m n gamma (1 - delta3 / 2) epsilon34 ->
  menne_3_11_open_property m n 1 M (delta3 / 2) s epsilon311a ->
  menne_3_11_open_property m n Q.+1 M (delta2 / 2) s epsilon311b ->
  0 < epsilon1 -> epsilon1 <= epsilon34 -> epsilon1 <= (2 * gamma)^-1 ->
  epsilon1 <= epsilon311a -> epsilon1 <= epsilon311b ->
  (mu C <= ((Q%:R + 1 - delta2) * omega * r ^+ n)%:E)%E ->
  (mu (menne_cylinder T a r (h + (delta4 * r)%:E)%E `\`
      menne_cylinder T a r (h - (2 * delta4 * r)%:E)%E) <=
    ((1 - delta3) * omega * r ^+ n)%:E)%E ->
  (mu U <= (M * omega * r ^+ n)%:E)%E ->
  Xs `<=` A ->
  (forall x, Xs x -> exists k : nat, partial_function_graph (metric_density n mu) x (k%:R)%:E) ->
  (forall x1 x2, Xs x1 -> Xs x2 -> N (Tm (x2 - x1)) <= s * N (x2 - x1)) ->
  (nonnegative_sum Xs (upper_metric_density n mu) <= (Q%:R)%:E)%E.
Proof.
move=> /andP [delta2_pos delta2_le1] delta3_pos M1 s0 kappa0 s_kappa kappa_delta4 property34
  property311a property311b e1_pos e1_34 e1_gamma e1_311a e1_311b mass_C slab mass_U sub_A nat_X
  flat_X.
have measure_mu := local_varifold_weight_is_measure integral_V.1.
have r2 : 0 < 2 * r by rewrite mulr_gt0.
have omega0 : 0 < omega := (euclidean_unit_ball_volumeE R n).2.
pose X' := Xs `&` [set x | (0 < upper_metric_density n mu x)%E].
have upper_nat x : Xs x -> exists k : nat, upper_metric_density n mu x = (k%:R)%:E.
  by move=> hx; have [k [hu _]] := nat_X x hx; exists k.
have upper0 x : Xs x -> (0 <= upper_metric_density n mu x)%E.
  by move=> hx; have [k ->] := upper_nat x hx; rewrite lee_fin.
have sum_X' : nonnegative_sum Xs (upper_metric_density n mu) =
    nonnegative_sum X' (upper_metric_density n mu).
  rewrite (nonnegative_sum_split [set x | (0 < upper_metric_density n mu x)%E] upper0).
  rewrite (@nonnegative_sum_zero _ _ (Xs `\` _)) ?adde0 // => x [hx /negP].
  by rewrite -leNgt => le0; apply/eqP; rewrite eq_le le0 upper0.
apply: nonnegative_sum_least=> F hF.
have [j hj] := menne_finite_sum_nat (fun x hx => upper_nat x (hF x hx)).
rewrite hj lee_fin ler_nat leqNgt; apply/negP=> Q_lt_j.
have big : (((Q.+1)%:R - 1 + delta2 / 2)%:E <=
    nonnegative_sum X' (lower_metric_density n mu))%E.
  have -> : nonnegative_sum X' (lower_metric_density n mu) =
      nonnegative_sum X' (upper_metric_density n mu).
    by apply: nonnegative_sum_ext=> x [hx _]; have [k [-> ->]] := nat_X x hx.
  rewrite -sum_X'; apply: le_trans (nonnegative_sum_upper _ hF); rewrite hj lee_fin.
  have : (Q.+1)%:R <= j%:R :> R by rewrite ler_nat.
  by rewrite -natr1; lra.
have sub_U : menne_ball_union X' (2 * r) `<=` U.
  by move=> y [z [hz _] hy]; exact: menne_3_15_center_ball (sub_A z hz).1 y hy.
have flat' : forall x y, X' x -> X' y -> N (Tm (y - x)) <= s * N (y - x).
  by move=> x y [hx _] [hy _]; exact: flat_X.
have flat_shift : forall x y, X' x -> X' y ->
    N (Tm (menne_3_15_shift y - menne_3_15_shift x)) <=
      s * N (menne_3_15_shift y - menne_3_15_shift x).
  move=> x y _ _; rewrite menne_3_15_shift_diff inner_norm0.
  by apply: mulr_ge0; [exact: ltW | exact: inner_norm_nonnegative].
have shift_X' : forall x, X' x -> N (menne_3_15_shift x - x) <= r /\
    Tm (menne_3_15_shift x - x) = menne_3_15_shift x - x.
  by move=> x [hx _]; exact: menne_3_15_shift_hypotheses (sub_A x hx).1.
have rM : r <= M * r by rewrite ler_peMl // ltW.
have rr : r + r <= 2 * r by rewrite mulr2n mulrDl mul1r.
have mass' : forall x, X' x -> measure_support mu x ->
    (mu (metric_open_ball x (2 * r)) <= (M * omega * (2 * r) ^+ n)%:E)%E.
  by move=> y [hy _] _; apply: menne_3_15_ball_mass (sub_A y hy).1 mass_U _; lra.
have good' : forall x rho, X' x -> measure_support mu x -> 0 < rho < 2 * r ->
    menne_good_ball mu variation tilt epsilon311b x rho.
  move=> y rho [hy upper_y] _ rho_range; apply: menne_good_ball_mono e1_311b _.
  have [Cy notBy] := sub_A y hy.
  exact: menne_3_15_A_good_balls Cy notBy upper_y rho rho_range.
have cones := property311b U V X' T r (2 * r) r menne_3_15_shift sub_U flat' flat_shift shift_X'
  (ltW r0) r2 r0 rM rr integral_V bounded_V big mass' good'.
have sub : \bigcup_(x in X') menne_cone_part T s x (menne_3_15_shift x) r `<=` C.
  move=> xi [x [hx upper_x] cone].
  have [Cx _] := sub_A x hx.
  have height := menne_3_15_height delta3_pos M1 s0 kappa0 s_kappa kappa_delta4 property34
    property311a e1_pos e1_34 e1_gamma e1_311a slab mass_U (sub_A x hx)
    (menne_upper_density_support measure_mu upper_x) upper_x.
  have [pxi sxi] := menne_3_15_cone_box s0 kappa0 s_kappa Cx cone.
  have close : Nm (sigma xi - sigma x) <= delta4 * r by apply: le_trans sxi _; nra.
  have up : Nm (sigma (xi - a)) <= Nm (sigma xi - sigma x) + Nm (sigma x - sigma a).
    have -> : sigma (xi - a) = (sigma xi - sigma x) + (sigma x - sigma a).
      by rewrite linearB /= addrA subrK.
    exact: inner_norm_triangle.
  apply/(menne_cylinder_projections projections); split=> //.
  apply: (@le_trans _ _ ((delta4 * r)%:E + (Nm (sigma x - sigma a))%:E)%E).
    by rewrite -EFinD lee_fin; lra.
  by rewrite -leeBrDl.
have := le_trans cones (le_trans (measure_mono measure_mu sub) mass_C).
rewrite lee_fin -natr1.
have : 0 < omega * r ^+ n by rewrite mulr_gt0 // exprn_gt0.
by nra.
Qed.

End ApproximationHeight.
