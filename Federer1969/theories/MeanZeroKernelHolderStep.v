(** Federer (1969), 5.2.8(3), p. 543, with the proof on p. 544: the
    last step of the proof of the Hölder estimate. If the truncated
    functions g_eps converge uniformly to g at the rate
    beta kappa_0 eps^delta / delta, if g_rho = 0, and if the partial
    derivatives of g_eps are bounded by C eps^(delta-1), then
    |g(x+h) - g(x)| <= (m C + 2 beta kappa_0 / delta) |h|^delta.
    With the bound of 5.2.8(1) for lambda = -m this gives
    h_delta(g) <= 2m [kappa_0 (1 + delta^(-1)) + kappa_1 (1-delta)^(-1)] beta.
    The statements are independent of the convolution integrals. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import RealNormUP GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerNorm HilbertFormCompactness NormPartialDerivative
  RealPower RealPowerSuccessor
  HomogeneousAnnulusPolarIntegrable PartialDerivativeCoordinateIncrement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [mean_zero_kernel_holder_constant]: Federer 5.2.8(3),
    p. 544, the arithmetic of the final constant: for m >= 1,
    m 2 [kappa_0 + kappa_1 (1-delta)^(-1)] beta + 2 beta kappa_0 / delta
      <= 2m [kappa_0 (1 + delta^(-1)) + kappa_1 (1-delta)^(-1)] beta. *)
Lemma mean_zero_kernel_holder_constant (R : realType) (m : nat)
    (delta beta kappa0 kappa1 : R) :
  (0 < m)%N -> 0 < delta < 1 -> 0 <= beta -> 0 <= kappa0 -> 0 <= kappa1 ->
  m%:R * (2 * (kappa0 + kappa1 * (1 - delta)^-1) * beta) +
    2 * beta * kappa0 / delta <=
  2 * m%:R * (kappa0 * (1 + delta^-1) + kappa1 * (1 - delta)^-1) * beta.
Proof.
move=> hm /andP [hd0 hd1] hb hk0 hk1.
have h2 : 2 <= 2 * m%:R :> R.
  rewrite -[X in X <= _]mulr1 ler_wpM2l //.
  by rewrite ler1n.
have hdinv : 0 <= delta^-1 by rewrite invr_ge0 ltW.
pose A := (kappa0 + kappa1 * (1 - delta)^-1) * beta.
pose Q := beta * kappa0 * delta^-1.
have hQ : 0 <= Q by rewrite /Q !mulr_ge0.
have hL : m%:R * (2 * (kappa0 + kappa1 * (1 - delta)^-1) * beta) +
    2 * beta * kappa0 / delta = 2 * m%:R * A + 2 * Q.
  by rewrite /A /Q; ring.
have hR : 2 * m%:R * (kappa0 * (1 + delta^-1) + kappa1 * (1 - delta)^-1) *
    beta = 2 * m%:R * A + 2 * m%:R * Q.
  by rewrite /A /Q; ring.
rewrite hL hR.
exact: (lerD (lexx _) (ler_wpM2r hQ h2)).
Qed.

(** Source for [mean_zero_kernel_derivative_bound]: Federer 5.2.8(3),
    p. 544: for lambda = -m the bound of 5.2.8(1),
    [kappa_0 + kappa_1 |m+lambda+delta-1|^(-1)] beta
      (rho^(m+lambda+delta-1) + eps^(m+lambda+delta-1)),
    is at most [kappa_0 + kappa_1 (1-delta)^(-1)] beta 2 eps^(delta-1)
    when 0 < eps <= rho, since delta - 1 < 0. *)
Lemma mean_zero_kernel_derivative_bound (R : realType) (m : nat)
    (delta beta kappa0 kappa1 rho e : R) :
  0 < delta < 1 -> 0 <= beta -> 0 <= kappa0 -> 0 <= kappa1 ->
  0 < e -> e <= rho ->
  (kappa0 + kappa1 * `|m%:R + - m%:R + delta - 1|^-1) * beta *
    (real_power rho (m%:R + - m%:R + delta - 1) +
      real_power e (m%:R + - m%:R + delta - 1)) <=
  (2 * (kappa0 + kappa1 * (1 - delta)^-1) * beta) * real_power e (delta - 1).
Proof.
move=> /andP [hd0 hd1] hb hk0 hk1 he her.
have hExp : m%:R + - m%:R + delta - 1 = delta - 1 :> R.
  by rewrite addrN add0r.
rewrite hExp.
have hAbs : `|delta - 1| = 1 - delta.
  by rewrite ltr0_norm ?opprB // subr_lt0.
rewrite hAbs.
have hr : 0 < rho := lt_le_trans he her.
have hq : 0 < 1 - delta by rewrite subr_gt0.
have hPow : real_power rho (delta - 1) <= real_power e (delta - 1).
  rewrite (real_power_inverse_exponent (delta - 1) hr).
  rewrite (real_power_inverse_exponent (delta - 1) he).
  rewrite opprB lef_pV2 ?posrE ?real_power_strictly_positive //.
  exact: (real_power_monotone (ltW he) her hq).
have hinv : 0 <= (1 - delta)^-1 by rewrite invr_ge0 ltW.
have hc : 0 <= (kappa0 + kappa1 * (1 - delta)^-1) * beta.
  by rewrite mulr_ge0 // addr_ge0 // mulr_ge0.
have hSum : real_power rho (delta - 1) + real_power e (delta - 1) <=
    2 * real_power e (delta - 1).
  by rewrite mulr2n mulrDl mul1r lerD2r.
apply: le_trans (ler_wpM2l hc hSum) _.
by rewrite mulrA [_ * 2]mulrC mulrA lexx.
Qed.

Section MeanZeroKernelHolderStep.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Variable W : lmodType R.
Variable NW : W -> R.
Hypothesis hNW : is_real_norm NW.

(** Source for [mean_zero_kernel_holder_step]: Federer 5.2.8(3),
    p. 544, proof: from |D_i g_eps(x)| <= C eps^(delta-1) and 3.1.1,
    |g_eps(x+h) - g_eps(x)| <= m C eps^(delta-1) |h|; with
    eps = inf {|h|, rho} and
    |g(x+h) - g(x)| <= |g_eps(x+h) - g_eps(x)| + 2 beta kappa_0 eps^delta / delta,
    where g_rho = 0 when |h| >= rho, one obtains
    |g(x+h) - g(x)| <= (m C + 2 beta kappa_0 / delta) |h|^delta. *)
Theorem mean_zero_kernel_holder_step (g : X -> W) (ge : R -> X -> W)
    (delta beta kappa0 rho C : R) :
  0 < delta -> 0 <= beta -> 0 <= kappa0 -> 0 < rho -> 0 <= C ->
  (forall e x, 0 < e <= rho ->
    NW (ge e x - g x) <= beta * kappa0 * real_power e delta / delta) ->
  (forall x, ge rho x = 0) ->
  (forall e, 0 < e < rho -> forall x i, exists v : W,
    has_norm_partial_derivative NW (ge e) x i v /\
    NW v <= C * real_power e (delta - 1)) ->
  forall x h, NW (g (x + h) - g x) <=
    (m%:R * C + 2 * beta * kappa0 / delta) * real_power (N h) delta.
Proof.
move=> hd hb hk hr hC hUnif hZero hDer x h.
pose n := N h.
have hn0 : 0 <= n := real_seminorm_nonnegative hN.1 h.
pose c := beta * kappa0 / delta.
have hc : 0 <= c by rewrite /c divr_ge0 // ?mulr_ge0 // ltW.
have hUc e y : 0 < e <= rho -> NW (ge e y - g y) <= c * real_power e delta.
  move=> hey; apply: le_trans (hUnif e y hey) _.
  by rewrite /c mulrAC lexx.
have hUs e y : 0 < e <= rho -> NW (g y - ge e y) <= c * real_power e delta.
  by move=> hey; rewrite (real_seminorm_subtract hNW.1); exact: hUc.
pose P := real_power n delta.
have hP : 0 <= P := real_power_nonnegative _ _.
have hmC : 0 <= m%:R * C * P by rewrite !mulr_ge0.
have hRHS : (m%:R * C + 2 * beta * kappa0 / delta) * real_power (N h) delta =
    m%:R * C * P + 2 * (c * P).
  by rewrite /P /n /c; ring.
rewrite hRHS.
have [hn|hn] := ltP 0 n; last first.
  have hn' : n = 0 by apply/eqP; rewrite eq_le hn hn0.
  have hh : h = 0 by apply: hN.2; exact: hn'.
  rewrite hh addr0 subrr (real_seminorm_zero hNW.1).
  by rewrite addr_ge0 // mulr_ge0 // mulr_ge0.
have [hnr|hnr] := ltP n rho.
- have hen : 0 < n <= rho by rewrite hn ltW.
  have hDn := hDer n (introT andP (conj hn hnr)).
  have hL : 0 <= C * real_power n (delta - 1) by rewrite mulr_ge0 ?real_power_nonnegative.
  have hInc := @partial_derivative_coordinate_increment R m W NW hNW (ge n)
    (C * real_power n (delta - 1)) hL hDn x h.
  have hPow : real_power n (delta - 1) * n = P.
    rewrite -[X in _ * X](real_power_one_exponent (ltW hn)).
    by rewrite -real_power_add_exponents_positive // subrK.
  have hMid : NW (ge n (x + h) - ge n x) <= m%:R * C * P.
    have hEq : m%:R * (C * real_power n (delta - 1)) * N h = m%:R * C * P.
      by rewrite -hPow /n; ring.
    by rewrite -hEq.
  have hSplit : g (x + h) - g x =
      (g (x + h) - ge n (x + h)) + ((ge n (x + h) - ge n x) + (ge n x - g x)).
    by rewrite !addrA subrK subrK.
  rewrite hSplit.
  apply: le_trans (real_seminorm_triangle hNW.1 _ _) _.
  apply: le_trans (lerD (lexx _) (real_seminorm_triangle hNW.1 _ _)) _.
  have h1 := hUs n (x + h) hen.
  have h3 := hUc n x hen.
  rewrite -/P in h1 h3.
  lra.
- have hrr : 0 < rho <= rho by rewrite hr lexx.
  have hSplit : g (x + h) - g x =
      (g (x + h) - ge rho (x + h)) + (ge rho x - g x).
    by rewrite !hZero subr0 add0r.
  rewrite hSplit.
  apply: le_trans (real_seminorm_triangle hNW.1 _ _) _.
  have h1 := hUs rho (x + h) hrr.
  have h3 := hUc rho x hrr.
  have hMono : c * real_power rho delta <= c * P.
    exact: (ler_wpM2l hc (real_power_monotone (ltW hr) hnr hd)).
  lra.
Qed.

(** Source for [mean_zero_kernel_holder_estimate]: Federer 5.2.8(3),
    p. 543, the third conclusion,
    h_delta(g) <= 2m [kappa_0 (1 + delta^(-1)) + kappa_1 (1-delta)^(-1)] beta,
    with the proof on p. 544. The hypothesis on the partial derivatives
    of g_eps is the estimate of 5.2.8(1) with lambda = -m, and m >= 1. *)
Theorem mean_zero_kernel_holder_estimate (g : X -> W) (ge : R -> X -> W)
    (delta beta kappa0 kappa1 rho : R) :
  (0 < m)%N -> 0 < delta < 1 -> 0 <= beta -> 0 <= kappa0 -> 0 <= kappa1 ->
  0 < rho ->
  (forall e x, 0 < e <= rho ->
    NW (ge e x - g x) <= beta * kappa0 * real_power e delta / delta) ->
  (forall x, ge rho x = 0) ->
  (forall e, 0 < e < rho -> forall x i, exists v : W,
    has_norm_partial_derivative NW (ge e) x i v /\
    NW v <= (kappa0 + kappa1 * `|m%:R + - m%:R + delta - 1|^-1) * beta *
      (real_power rho (m%:R + - m%:R + delta - 1) +
        real_power e (m%:R + - m%:R + delta - 1))) ->
  forall x h, NW (g (x + h) - g x) <=
    2 * m%:R * (kappa0 * (1 + delta^-1) + kappa1 * (1 - delta)^-1) * beta *
      real_power (N h) delta.
Proof.
move=> hm hd hb hk0 hk1 hr hUnif hZero hDer x h.
have /andP [hd0 hd1] := hd.
pose C := 2 * (kappa0 + kappa1 * (1 - delta)^-1) * beta.
have hinv : 0 <= (1 - delta)^-1 by rewrite invr_ge0 subr_ge0 ltW.
have hC : 0 <= C by rewrite /C !mulr_ge0 // addr_ge0 // mulr_ge0.
have hDerC e : 0 < e < rho -> forall y i, exists v : W,
    has_norm_partial_derivative NW (ge e) y i v /\
    NW v <= C * real_power e (delta - 1).
  move=> /andP [he her] y i.
  have [v [hv hvB]] := hDer e (introT andP (conj he her)) y i.
  exists v; split=> //.
  apply: le_trans hvB _.
  exact: (mean_zero_kernel_derivative_bound m hd hb hk0 hk1 he (ltW her)).
have hStep := mean_zero_kernel_holder_step hd0 hb hk0 hr hC hUnif hZero hDerC x h.
apply: le_trans hStep _.
apply: ler_wpM2r; first exact: real_power_nonnegative.
exact: (mean_zero_kernel_holder_constant hm hd hb hk0 hk1).
Qed.
End MeanZeroKernelHolderStep.
