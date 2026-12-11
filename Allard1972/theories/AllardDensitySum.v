(** Allard (1972), 6.2, p. 458. Corresponding to 1 < λ, 1 ≤ μ and a
    positive integer ν there is γ > 0 such that, whenever W is open,
    V ∈ V_k(W) has Radon first variation, T ∈ G(n, k), Y is a finite set
    with at most ν elements, 0 < R, {x : dist(x, Y) ≤ R} ⊆ W,
    diam Y ≤ γR, |y − z| ≤ μ|T^⊥(y − z)| for y, z ∈ Y, and
      R ||δV|| B(y, r) ≤ γ ||V|| B(y, r),
      ∫_{B(y, r) × G(n, k)} ||S − T|| dV(x, S) ≤ γ ||V|| B(y, r)
    for y ∈ Y and 0 < r < R, the densities Θ^k(||V||, y), y ∈ Y, are real
    and α(k) Σ_{y ∈ Y} Θ^k(||V||, y) ≤ λ R^{-k} ||V||{x : dist(x, Y) ≤ R}.
    The statement follows the blueprint (theorem al:6.2 and remark
    rem:6.2): W is an open set containing the closed R neighbourhood of Y
    instead of R^n, T is quantified, and ||δV|| is assumed to be a Radon
    measure on W. The proof is the blueprint's induction on ν via 6.1.
    Divergences of form: the property of γ is the Definition
    [allard_6_2_property]; the tilt integral is Federer's upper integral
    ([allard_tilt_integral]); the densities are given by a function θ
    through the graph of the density; the inequality holds in [0, ∞]. The
    constant M of the inductive step is chosen explicitly through the bound
    (1 + x)^k ≤ 1 + x k 2^k for 0 ≤ x ≤ 1 ([allard_pow_bound]), and ξ as
    a minimum of explicit bounds; these are details of the blueprint's
    choices. The result is conditional on blueprint lemma new:mono
    ([allard_new_mono_statement]) and on Allard 4.10(2)
    ([allard_4_10_2_statement]), which enter as hypotheses. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom RealMetricBackground MetricClosedBalls MetricSubsetBackground EuclideanClosedBallCompact
  EuclideanBallVolume MetricDensities PositiveRadiusLimits ExtendedRealBounds
  MetricDensityNumericalBounds MeasureUP MeasureBasic MeasurePushforward PartialFunctionUP
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardFiniteSetGeometry AllardMonotonicityLemmaStatement
  AllardSliceVariationStatement AllardOrthogonalComplement AllardSplittingLocal
  AllardSplittingDensity AllardSplittingLemma.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [allard_density_value_ge0]: Federer 2.10.19, p. 181: a
    density of a measure is nonnegative. Supporting lemma. *)
Lemma allard_density_value_ge0 (R : realType) (X : metricType R) (m : nat)
    (mu : set X -> \bar R) (y : X) (c : R) :
  is_measure mu -> partial_function_graph (metric_density m mu) y c%:E -> 0 <= c.
Proof.
move=> hm [_ low]; rewrite -lee_fin -low.
apply: le_trans (positive_radius_lower_ge_level _ ltr01).
apply: extended_real_inf_greatest=> _ [r [/andP [r0 _] ->]].
exact: metric_ball_density_nonnegative.
Qed.

(** Source for [allard_sum_partition]: summation over a partition of a
    finite set into three parts. Supporting lemma. *)
Lemma allard_sum_partition (R : realType) (I : choiceType) (Y Y0 Y1 Y2 : {fset I})
    (F : I -> R) :
  (Y0 `|` Y1 `|` Y2)%fset = Y -> (Y0 `&` Y1)%fset = fset0 -> (Y0 `&` Y2)%fset = fset0 ->
  (Y1 `&` Y2)%fset = fset0 ->
  \sum_(y <- Y) F y = \sum_(y <- Y0) F y + \sum_(y <- Y1) F y + \sum_(y <- Y2) F y.
Proof.
move=> part d01 d02 d12; subst Y.
have n01 y : (y \in Y0) && (y \in Y1) = false by rewrite -in_fsetI d01 in_fset0.
have n02 y : (y \in Y0) && (y \in Y2) = false by rewrite -in_fsetI d02 in_fset0.
have n12 y : (y \in Y1) && (y \in Y2) = false by rewrite -in_fsetI d12 in_fset0.
rewrite (big_fsetID _ (mem Y0)) -addrA; congr (_ + _).
  apply: eq_fbigl=> y; rewrite !inE /=.
  by move: (n01 y) (n02 y); case: (y \in Y0); case: (y \in Y1); case: (y \in Y2).
rewrite (big_fsetID _ (mem Y1)); congr (_ + _); apply: eq_fbigl=> y; rewrite !inE /=.
- by move: (n01 y) (n02 y); case: (y \in Y0); case: (y \in Y1); case: (y \in Y2).
- move: (n01 y) (n02 y) (n12 y).
  by case: (y \in Y0); case: (y \in Y1); case: (y \in Y2).
Qed.

(** Source for [allard_pow_bound]: (1 + x)^k ≤ 1 + x k 2^k for
    0 ≤ x ≤ 1, used to choose M in the proof of 6.2. Supporting lemma. *)
Lemma allard_pow_bound (R : realType) (x : R) (k : nat) :
  0 <= x -> x <= 1 -> (1 + x) ^+ k <= 1 + x * k%:R * 2 ^+ k.
Proof.
move=> x0 x1; elim: k=> [|k IH]; first by rewrite expr0 mulr0 mul0r addr0.
rewrite exprS.
have h1 : (1 + x) * (1 + x) ^+ k <= (1 + x) * (1 + x * k%:R * 2 ^+ k).
  by apply: ler_wpM2l; [lra | exact: IH].
apply: le_trans h1 _.
have t0 : 0 <= x * k%:R * 2 ^+ k by rewrite !mulr_ge0 ?exprn_ge0.
have t1 : x * (x * k%:R * 2 ^+ k) <= x * k%:R * 2 ^+ k.
  by rewrite -[X in _ <= X]mul1r; apply: ler_wpM2r.
have p1 : 1 <= 2 ^+ k :> R by rewrite exprn_ege1 // ler1n.
have e : x * k.+1%:R * 2 ^+ k.+1 = 2 * (x * k%:R * 2 ^+ k) + 2 * (x * 2 ^+ k).
  by rewrite exprS -addn1 natrD; ring.
rewrite e.
have t2 : x <= 2 * (x * 2 ^+ k).
  rewrite mulrCA -[X in X <= _]mulr1; apply: (ler_wpM2l x0).
  by apply: le_trans p1 _; rewrite ler_peMl ?exprn_ge0 // ler1n.
lra.
Qed.

(** Source for [allard_6_2_combine]: the final estimate of the inductive
    step in the proof of 6.2, p. 458: from 6.1(12) and the estimates for
    Y_1 and Y_2, with a = (α η^k)^{-1}. Supporting lemma. *)
Lemma allard_6_2_combine (R : realType) (alpha lam' a cA c s0 s1 s2 : R)
    (x1 x2 wA : \bar R) :
  0 < alpha -> 1 <= lam' -> 0 <= a -> 0 <= s0 -> (0 <= x1)%E -> (0 <= x2)%E -> (0 <= wA)%E ->
  lam' * alpha * cA <= c ->
  (s0%:E + a%:E * x1 + a%:E * x2 <= cA%:E * wA)%E ->
  ((alpha * s1)%:E <= (lam' * alpha * a)%:E * x1)%E ->
  ((alpha * s2)%:E <= (lam' * alpha * a)%:E * x2)%E ->
  ((alpha * (s0 + s1 + s2))%:E <= c%:E * wA)%E.
Proof.
move=> alpha0 lam1 a0 s00 x10 x20 wA0 hc h12 h1 h2.
have la0 : 0 <= lam' * alpha.
  by apply: mulr_ge0; [exact: le_trans ler01 lam1 | exact: ltW].
rewrite !mulrDr !EFinD -addeA.
apply: le_trans (leeD (lexx _) (leeD h1 h2)) _.
have a1 : (0 <= a%:E * x1)%E by rewrite mule_ge0 // lee_fin.
have a2 : (0 <= a%:E * x2)%E by rewrite mule_ge0 // lee_fin.
have al0 : (0 <= alpha%:E)%E by rewrite lee_fin ltW.
rewrite !EFinM -!muleA -ge0_muleDr ?mule_ge0 //.
rewrite -ge0_muleDr //.
have hs0 : ((alpha * s0)%:E <= lam'%:E * (alpha%:E * s0%:E))%E.
  rewrite -!EFinM lee_fin mulrA.
  have -> : lam' * alpha * s0 = alpha * s0 * lam' by ring.
  by apply: ler_peMr=> //; rewrite mulr_ge0 // ltW.
apply: le_trans (leeD hs0 (lexx _)) _.
rewrite -ge0_muleDr ?mule_ge0 ?adde_ge0 // ?lee_fin //.
rewrite -ge0_muleDr ?adde_ge0 ?lee_fin // addeA muleA -EFinM.
apply: le_trans (lee_wpmul2l _ h12) _; first by rewrite lee_fin.
by rewrite muleA -EFinM; apply: lee_wpmul2r.
Qed.

Section AllardDensitySumArithmetic.
Variable R : realType.

(** Elementary inequalities used in the proof of 6.2. Supporting lemmas. *)
Local Lemma arith_M_bound (A Bx c p : R) :
  p <= 1 + A -> 2 * A + 4 * Bx <= c - 1 -> 0 <= Bx -> 1 < c -> p + Bx < c.
Proof. by lra. Qed.

Local Lemma arith_half : 0 < 1 / 2 :> R /\ 1 / 2 < 1 :> R.
Proof. by split; lra. Qed.

Local Lemma arith_M_ge (g B M : R) :
  M = 2 + g + B -> 0 <= g -> 0 <= B -> [/\ 1 < M, g <= M & B <= M].
Proof. by move=> ->; split; lra. Qed.

End AllardDensitySumArithmetic.

Section AllardDensitySum.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation G := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation exp := (@RealExponential.exponential R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation laws := (@RealExponential.laws R).
Local Notation diam := (@allard_finite_diameter R X).
Local Notation nbhd := (@allard_finite_neighbourhood R X).
Local Notation Tp T := (orthogonal_projector_perp (set_val T : Hom E E)).

(** Source for [allard_6_2_property]: the property of γ in Allard 6.2,
    p. 458, in the form of the blueprint (theorem al:6.2): for every open
    W, V ∈ V_k(W) with Radon first variation, T ∈ G(n, k), finite Y with at
    most ν elements and 0 < R with {x : dist(x, Y) ≤ R} ⊆ W, diam Y ≤ γR,
    |y − z| ≤ μ|T^⊥(y − z)| for y, z ∈ Y, and the first variation and tilt
    bounds with γ, the densities Θ^k(||V||, y) = θ(y) are real and
    α(k) Σ_{y ∈ Y} θ(y) ≤ λ R^{-k} ||V||{x : dist(x, Y) ≤ R}.
    Definition. *)
Definition allard_6_2_property (lambda mu : R) (nu : nat) (gamma : R) : Prop :=
  forall (W : set X) (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R) (T : G)
      (Y : {fset X}) (Rad : R),
    let weight := varifold_weight (@allard_local_to_ambient R n k W V) in
    let variation := @allard_local_total_first_variation R n k W V in
    open W -> @allard_local_varifold R n k W V ->
    (forall C : set X, compact C -> C `<=` W -> (variation C < +oo)%E) ->
    0 < Rad -> nbhd Y Rad `<=` W -> (#|` Y| <= nu)%N -> diam Y <= gamma * Rad ->
    (forall y z : X, y \in Y -> z \in Y -> N ((y : E) - z) <= mu * N (Tp T ((y : E) - z))) ->
    (forall y r, y \in Y -> 0 < r -> r < Rad ->
      (Rad%:E * variation (Ball y r) <= gamma%:E * weight (Ball y r))%E) ->
    (forall y r, y \in Y -> 0 < r -> r < Rad ->
      (@allard_tilt_integral R n k W V T (Ball y r) <= gamma%:E * weight (Ball y r))%E) ->
    exists theta : X -> R,
      (forall y, y \in Y -> partial_function_graph (metric_density k weight) y (theta y)%:E) /\
      ((alpha * \sum_(y <- Y) theta y)%:E <= (lambda / Rad ^+ k)%:E * weight (nbhd Y Rad))%E.

(** Source for [allard_6_2_base]: the second paragraph of the proof of
    Allard 6.2, p. 458: if 0 < γ and exp γ ≤ λ, then γ has the property of
    6.2 for ν = 1, by blueprint lemma new:mono with Λ = γ/R. Supporting
    result. *)
Lemma allard_6_2_base (hmono : allard_new_mono_statement R n k) (lambda mu gamma : R) :
  (1 <= k)%N -> 0 < gamma -> exp gamma <= lambda -> allard_6_2_property lambda mu 1 gamma.
Proof.
move=> k1 gamma0 exp_le W V T Y Rad weight variation open_W is_V radon_V Rad0 nbhd_W card1
  _ _ hyp5 _.
have [measure_V _] := is_V.
have weight_measure : is_measure weight.
  by apply: measure_pushforward_is_measure; exact: measure_pushforward_is_measure.
have lam0 : 0 < lambda := lt_le_trans (real_exponential_positive laws gamma) exp_le.
have c0 : 0 <= lambda / Rad ^+ k by rewrite divr_ge0 ?ltW ?exprn_gt0.
case: (fset_0Vmem Y)=> [Y0|[y yY]].
  exists (fun _ => 0); split=> [y|]; first by rewrite Y0 in_fset0.
  rewrite Y0 big_seq_fset0 mulr0; apply: mule_ge0; first by rewrite lee_fin.
  exact: measure_nonnegative weight_measure _.
have Yy : Y = [fset y]%fset.
  by apply/eqP; rewrite eq_sym eqEfcard fsub1set yY cardfs1.
have ballW : Ball y Rad `<=` W.
  by apply: subset_trans nbhd_W; exact: allard_finite_neighbourhood_ball.
have [fin [c [hc bound]] _] := allard_6_1_density hmono k1 open_W is_V radon_V Rad0 ballW
  (ltW gamma0) (fun r r0 rR => hyp5 y r yY r0 rR).
have hb : alpha * c <= (Rad ^+ k)^-1 * fine (weight (Ball y Rad)) * exp gamma :=
  bound Rad Rad0 (lexx _).
have finR : weight (Ball y Rad) = (fine (weight (Ball y Rad)))%:E := fin Rad Rad0 (lexx _).
have w0 : 0 <= fine (weight (Ball y Rad)).
  by rewrite fine_ge0 //; exact: measure_nonnegative weight_measure _.
exists (fun _ => c); split=> [z|]; first by rewrite Yy in_fset1=> /eqP ->.
rewrite Yy big_seq_fset1.
apply: le_trans (_ : _ <= (lambda / Rad ^+ k)%:E * weight (Ball y Rad))%E _.
  rewrite finR -EFinM lee_fin; apply: le_trans hb _.
  have -> : (Rad ^+ k)^-1 * fine (weight (Ball y Rad)) * exp gamma =
      exp gamma * ((Rad ^+ k)^-1 * fine (weight (Ball y Rad))) by ring.
  have -> : lambda / Rad ^+ k * fine (weight (Ball y Rad)) =
      lambda * ((Rad ^+ k)^-1 * fine (weight (Ball y Rad))) by ring.
  by apply: ler_wpM2r=> //; rewrite mulr_ge0 // invr_ge0 exprn_ge0 // ltW.
apply: lee_wpmul2l; first by rewrite lee_fin.
apply: (measure_mono weight_measure).
by apply: allard_finite_neighbourhood_ball; rewrite in_fset1.
Qed.

(** Source for [allard_6_2_step]: the inductive step in the proof of
    Allard 6.2, p. 458, with λ' = λ^{1/2}, via 6.1. Supporting result. *)
Lemma allard_6_2_step (hmono : allard_new_mono_statement R n k)
    (h4102 : allard_4_10_2_statement R n k) (mu : R) (nu : nat) :
  (1 <= k)%N -> 1 <= mu -> (0 < nu)%N ->
  (forall lambda', 1 < lambda' ->
    exists2 gamma', 0 < gamma' & allard_6_2_property lambda' mu nu gamma') ->
  forall lambda, 1 < lambda ->
    exists2 gamma, 0 < gamma & allard_6_2_property lambda mu nu.+1 gamma.
Proof.
move=> k1 mu1 nu0 IH lambda lam1.
have lam0 : 0 < lambda := lt_trans ltr01 lam1.
pose lam' := Num.sqrt lambda.
pose c := Num.sqrt lam'.
have lam'1 : 1 < lam' by rewrite /lam' -sqrtr1 ltr_sqrt.
have lam'0 : 0 < lam' := lt_trans ltr01 lam'1.
have c1 : 1 < c by rewrite /c -sqrtr1 ltr_sqrt.
have c0 : 0 < c := lt_trans ltr01 c1.
have lamE : lam' * (c * c) = lambda.
  by rewrite -expr2 sqr_sqrtr ?ltW // -expr2 sqr_sqrtr ?ltW.
have [gamma' gamma'0 adm] := IH lam' lam'1.
pose Bf : R := 2 * k%:R * 2 ^+ k + 4 * nu.+1%:R.
have Bf0 : 0 <= Bf by rewrite /Bf addr_ge0 // !mulr_ge0 ?exprn_ge0 ?ler0n.
pose M := 2 + gamma'^-1 + Bf / (c - 1).
have c10 : 0 < c - 1 by rewrite subr_gt0.
have g'0 : 0 <= gamma'^-1 by rewrite invr_ge0 ltW.
have [M1 Mg MB] := arith_M_ge (erefl M) g'0 (divr_ge0 Bf0 (ltW c10)).
have M0 : 0 < M := lt_trans ltr01 M1.
have Mg1 : 1 <= M * gamma'.
  by have := ler_wpM2r (ltW gamma'0) Mg; rewrite mulVf ?gt_eqF.
have hMB : Bf <= M * (c - 1) by rewrite -ler_pdivrMr.
have Mbound : (1 + M^-1) ^+ k + nu.+1%:R / M < c.
  have x0 : 0 <= M^-1 by rewrite invr_ge0 ltW.
  have x1 : M^-1 <= 1 by rewrite invf_le1 ?ltW.
  have p := allard_pow_bound k x0 x1.
  have hB : 2 * (M^-1 * k%:R * 2 ^+ k) + 4 * (M^-1 * nu.+1%:R) <= c - 1.
    have h := ler_wpM2l x0 hMB; rewrite mulrA mulVf ?gt_eqF // mul1r in h.
    apply: le_trans h; rewrite le_eqVlt; apply/orP; left; apply/eqP.
    by rewrite /Bf; ring.
  rewrite [nu.+1%:R / M]mulrC.
  by apply: arith_M_bound p hB _ c1; rewrite mulr_ge0.
pose q := 3 * nu%:R * M * mu.
have q1 : 1 <= q.
  rewrite /q; apply: mulr_ege1 mu1; apply: mulr_ege1 (ltW M1).
  by rewrite -natrM ler1n muln_gt0 nu0.
have q0 : 0 < q := lt_le_trans ltr01 q1.
pose b9 := gamma' / (2 * M * nu.+1%:R * c * q ^+ k.+1).
pose b10 := gamma' / (M * c * q ^+ k).
pose xi := Num.min (1 / 2) (Num.min (log c) (Num.min b9 b10)).
have [half0 half1] := @arith_half R.
have logc0 : 0 < log c.
  rewrite -(real_exponential_strict_order laws) (real_exponential_zero laws).
  by rewrite (real_exponential_logarithm laws).
have loglam0 : 0 < log lambda.
  rewrite -(real_exponential_strict_order laws) (real_exponential_zero laws).
  by rewrite (real_exponential_logarithm laws).
have p9 : 0 < 2 * M * nu.+1%:R * c * q ^+ k.+1 by rewrite !mulr_gt0 ?exprn_gt0 ?ltr0n.
have p10 : 0 < M * c * q ^+ k by rewrite !mulr_gt0 ?exprn_gt0.
have b90 : 0 < b9 by rewrite /b9 divr_gt0.
have b100 : 0 < b10 by rewrite /b10 divr_gt0.
have xi0 : 0 < xi by rewrite /xi !lt_min half0 logc0 b90 b100.
have xi_half : xi <= 1 / 2 by rewrite /xi ge_min lexx.
have xi1 : xi < 1 := le_lt_trans xi_half half1.
have xi_log : xi <= log c by rewrite /xi !ge_min lexx /= orbT.
have xi_b9 : xi <= b9 by rewrite /xi !ge_min lexx /= !orbT.
have xi_b10 : xi <= b10 by rewrite /xi !ge_min lexx /= !orbT.
have expxi : exp xi <= c.
  by rewrite -[X in _ <= X](real_exponential_logarithm laws c0) real_exponential_order.
have exp0 : 0 < exp xi := real_exponential_positive laws xi.
have C9xi : 2 * M * nu.+1%:R * exp xi * q ^+ k.+1 * xi <= gamma'.
  have -> : 2 * M * nu.+1%:R * exp xi * q ^+ k.+1 * xi =
      (2 * M * nu.+1%:R * q ^+ k.+1 * xi) * exp xi by ring.
  apply: le_trans (ler_wpM2l _ expxi) _.
    by rewrite !mulr_ge0 ?exprn_ge0 ?ler0n ?ltW.
  have -> : 2 * M * nu.+1%:R * q ^+ k.+1 * xi * c = (2 * M * nu.+1%:R * c * q ^+ k.+1) * xi.
    by ring.
  apply: le_trans (ler_wpM2l (ltW p9) xi_b9) _.
  by rewrite /b9 mulrCA mulfV ?gt_eqF // mulr1.
have C10xi : M * exp xi * q ^+ k * xi <= gamma'.
  have -> : M * exp xi * q ^+ k * xi = (M * q ^+ k * xi) * exp xi by ring.
  apply: le_trans (ler_wpM2l _ expxi) _.
    by rewrite !mulr_ge0 ?exprn_ge0 ?ltW.
  have -> : M * q ^+ k * xi * c = (M * c * q ^+ k) * xi by ring.
  apply: le_trans (ler_wpM2l (ltW p10) xi_b10) _.
  by rewrite /b10 mulrCA mulfV ?gt_eqF // mulr1.
have M10 : 0 < M + 1 by rewrite addr_gt0.
clearbody xi.
pose gamma := Num.min xi (Num.min (M + 1)^-1 (log lambda)).
have gamma0 : 0 < gamma.
  by rewrite /gamma lt_min xi0 /= lt_min loglam0 invr_gt0 M10.
have g_xi : gamma <= xi by rewrite /gamma ge_min lexx.
have g_M : gamma <= (M + 1)^-1 by rewrite /gamma !ge_min lexx /= orbT.
have g_log : gamma <= log lambda by rewrite /gamma !ge_min lexx /= !orbT.
have exp_g : exp gamma <= lambda.
  by rewrite -[X in _ <= X](real_exponential_logarithm laws lam0) real_exponential_order.
exists gamma=> // W V T Y Rad weight variation open_W is_V radon_V Rad0 nbhd_W card diamY hyp3
  hyp5 hyp6.
case: (leqP #|` Y| 1)=> [small|two].
  exact: (allard_6_2_base hmono k1 gamma0 exp_g) W V T Y Rad open_W is_V radon_V Rad0 nbhd_W
    small diamY hyp3 hyp5 hyp6.
have [measure_V _] := is_V.
have weight_measure Z : @allard_local_varifold R n k W Z ->
    is_measure (varifold_weight (@allard_local_to_ambient R n k W Z)).
  move=> [hZ _].
  by apply: measure_pushforward_is_measure; exact: measure_pushforward_is_measure.
have hyp4 : (M + 1) * diam Y <= Rad.
  have hMg : (M + 1) * gamma <= 1.
    by have := ler_wpM2l (ltW M10) g_M; rewrite mulfV ?gt_eqF.
  apply: le_trans (ler_wpM2l (ltW M10) diamY) _.
  rewrite mulrA -[X in _ <= X]mul1r; apply: ler_wpM2r hMg.
  exact: ltW.
have hyp5' y r : y \in Y -> 0 < r -> r < Rad ->
    (Rad%:E * variation (Ball y r) <= xi%:E * weight (Ball y r))%E.
  move=> yY r0 rR; apply: le_trans (hyp5 y r yY r0 rR) _.
  apply: lee_wpmul2r; last by rewrite lee_fin.
  exact: measure_nonnegative (weight_measure _ is_V) _.
have hyp6' y r : y \in Y -> 0 < r -> r < Rad ->
    (@allard_tilt_integral R n k W V T (Ball y r) <= xi%:E * weight (Ball y r))%E.
  move=> yY r0 rR; apply: le_trans (hyp6 y r yY r0 rR) _.
  apply: lee_wpmul2r; last by rewrite lee_fin.
  exact: measure_nonnegative (weight_measure _ is_V) _.
have xi01 : 0 < xi < 1 by rewrite xi0 xi1.
have card2 : (2 <= #|` Y| <= nu.+1)%N by rewrite two card.
have [theta [V1 [V2 [Y0 [Y1 [Y2 [hdens [l1 r1 l2 r2] [part d01 d02 d12] [_ c1' c2']
    [e1 e2 h12]]]]]]]] := @allard_6_1_of_statements R n k W hmono h4102 V nu mu xi M Rad T Y k1 nu0 mu1 xi01
  M1 Rad0 open_W nbhd_W is_V radon_V card2 hyp3 hyp4 hyp5' hyp6'.
have d0 : 0 < diam Y := allard_finite_diameter_pos two.
pose eta := M * diam Y.
have eta0 : 0 < eta := mulr_gt0 M0 d0.
have eta_R : eta <= Rad.
  by apply: le_trans hyp4; rewrite /eta ler_wpM2r ?lerDl // ltW.
have apply_j (Vj : set (@metric_subset R GB (pi @^-1` W)) -> \bar R) (Yj : {fset X}) :
    @allard_local_varifold R n k W Vj ->
    (forall C : set X, compact C -> C `<=` W ->
      (@allard_local_total_first_variation R n k W Vj C < +oo)%E) ->
    (Yj `<=` Y)%fset -> (#|` Yj| <= nu)%N ->
    allard_6_1_estimates Vj Yj T theta eta xi (2 * M * nu.+1%:R * exp xi * q ^+ k.+1)
      (M * exp xi * q ^+ k) ->
    ((alpha * \sum_(y <- Yj) theta y)%:E <= (lam' / eta ^+ k)%:E *
      varifold_weight (@allard_local_to_ambient R n k W Vj) (nbhd Yj eta))%E.
  move=> lj rj sub cardj est.
  have nbhd_j : nbhd Yj eta `<=` W.
    exact: subset_trans (allard_finite_neighbourhood_mono sub eta_R) nbhd_W.
  have diam_j : diam Yj <= gamma' * eta.
    apply: le_trans (allard_finite_diameter_subset sub) _.
    rewrite /eta mulrA -[X in X <= _]mul1r; apply: ler_wpM2r.
      exact: allard_finite_diameter_ge0.
    by rewrite mulrC.
  have hyp3_j y z : y \in Yj -> z \in Yj ->
      N ((y : E) - z) <= mu * N (Tp T ((y : E) - z)).
    by move=> hy hz; apply: hyp3; [exact: (fsubsetP sub) | exact: (fsubsetP sub)].
  have hyp5_j y r : y \in Yj -> 0 < r -> r < eta ->
      (eta%:E * @allard_local_total_first_variation R n k W Vj (Ball y r) <=
        gamma'%:E * varifold_weight (@allard_local_to_ambient R n k W Vj) (Ball y r))%E.
    move=> yj r0 r_eta; have [h9 _ _] := est y yj.
    apply: le_trans (h9 r r0 r_eta) _; apply: lee_wpmul2r; last by rewrite lee_fin.
    exact: measure_nonnegative (weight_measure _ lj) _.
  have hyp6_j y r : y \in Yj -> 0 < r -> r < eta ->
      (@allard_tilt_integral R n k W Vj T (Ball y r) <=
        gamma'%:E * varifold_weight (@allard_local_to_ambient R n k W Vj) (Ball y r))%E.
    move=> yj r0 r_eta; have [_ h10 _] := est y yj.
    apply: le_trans (h10 r r0 r_eta) _; apply: lee_wpmul2r; last by rewrite lee_fin.
    exact: measure_nonnegative (weight_measure _ lj) _.
  have [thetaj [hj bound]] := adm W Vj T Yj eta open_W lj rj eta0 nbhd_j cardj diam_j hyp3_j
    hyp5_j hyp6_j.
  have -> : \sum_(y <- Yj) theta y = \sum_(y <- Yj) thetaj y.
    rewrite !big_seq; apply: eq_bigr=> y yj.
    have [_ _ h11] := est y yj.
    by have [] := partial_function_single_valued h11 (hj y yj).
  exact: bound.
have sub0 : (Y0 `<=` Y)%fset.
  by rewrite -part; apply/fsubsetP=> y hy; rewrite !in_fsetU hy.
have sub1 : (Y1 `<=` Y)%fset.
  by rewrite -part; apply/fsubsetP=> y hy; rewrite !in_fsetU hy orbT.
have sub2 : (Y2 `<=` Y)%fset.
  by rewrite -part; apply/fsubsetP=> y hy; rewrite !in_fsetU hy orbT.
have hY1 := apply_j V1 Y1 l1 r1 sub1 c1' e1.
have hY2 := apply_j V2 Y2 l2 r2 sub2 c2' e2.
exists theta; split=> [y yY|]; first exact: hdens.
rewrite (allard_sum_partition theta part d01 d02 d12).
have alpha0 : 0 < alpha := (euclidean_unit_ball_volumeE R k).2.
have etak0 : 0 < eta ^+ k by rewrite exprn_gt0.
have ea : lam' * alpha * (alpha * eta ^+ k)^-1 = lam' / eta ^+ k.
  by field; rewrite !gt_eqF.
have s00 : 0 <= \sum_(y <- Y0) theta y.
  rewrite big_seq; apply: sumr_ge0=> y y0.
  exact: allard_density_value_ge0 (weight_measure _ is_V) (hdens y (fsubsetP sub0 y y0)).
have Rk0 : 0 < Rad ^+ k by rewrite exprn_gt0.
have hc : lam' * alpha * ((((1 + M^-1) ^+ k + nu.+1%:R / M) * exp xi) / (alpha * Rad ^+ k))
    <= lambda / Rad ^+ k.
  have -> : lam' * alpha * ((((1 + M^-1) ^+ k + nu.+1%:R / M) * exp xi) /
      (alpha * Rad ^+ k)) = (lam' * (((1 + M^-1) ^+ k + nu.+1%:R / M) * exp xi)) / Rad ^+ k.
    by field; rewrite !gt_eqF.
  rewrite -lamE; apply: ler_wpM2r; first by rewrite invr_ge0 ltW.
  apply: ler_wpM2l; first exact: ltW.
  apply: ler_pM.
  - apply: addr_ge0; first by apply: exprn_ge0; rewrite addr_ge0 // invr_ge0 ltW.
    by rewrite divr_ge0 // ltW.
  - exact: ltW.
  - exact: ltW Mbound.
  - exact: expxi.
apply: (@allard_6_2_combine R alpha lam' ((alpha * eta ^+ k)^-1) _ (lambda / Rad ^+ k)
  _ _ _ _ _ _ alpha0 (ltW lam'1) _ s00 _ _ _ hc h12).
- by rewrite invr_ge0 ltW // mulr_gt0.
- exact: measure_nonnegative (weight_measure _ l1) _.
- exact: measure_nonnegative (weight_measure _ l2) _.
- exact: measure_nonnegative (weight_measure _ is_V) _.
- by rewrite ea.
- by rewrite ea.
Qed.

(** Source for [allard_6_2_of_statements]: Allard 6.2, p. 458, in the form of the
    blueprint (theorem al:6.2 and remark rem:6.2). Principal result,
    conditional on blueprint lemma new:mono and on Allard 4.10(2). *)
Theorem allard_6_2_of_statements (hmono : allard_new_mono_statement R n k)
    (h4102 : allard_4_10_2_statement R n k) (lambda mu : R) (nu : nat) :
  (1 <= k)%N -> 1 < lambda -> 1 <= mu -> (0 < nu)%N ->
  exists2 gamma : R, 0 < gamma & allard_6_2_property lambda mu nu gamma.
Proof.
move=> k1 lam1 mu1 nu0; elim: nu nu0 lambda lam1=> [//|nu IH] _ lambda lam1.
case: nu IH=> [_|nu IH].
  have lam0 : 0 < lambda := lt_trans ltr01 lam1.
  have loglam0 : 0 < log lambda.
    rewrite -(real_exponential_strict_order laws) (real_exponential_zero laws).
    by rewrite (real_exponential_logarithm laws).
  exists (log lambda)=> //.
  apply: allard_6_2_base=> //.
  by rewrite (real_exponential_logarithm laws).
by apply: allard_6_2_step=> // lambda' lam'1; exact: IH.
Qed.



End AllardDensitySum.
