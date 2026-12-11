(** Federer (1969), 4.2.25, pp. 420-421: the numerical part of the
    proof of the observation
      script-F_K(R) <= c N(R)^((m+1)/m),   c = 9 (2 n^(2m+2))^4.
    Supporting file.

    Printed proof for m > 1: "applying 4.2.10 twice to choose
      X in I_(m,K)(R^n) with dX = dR, M(X) <= gamma^alpha M(dR)^alpha,
      Y in I_(m+1,K)(R^n) with dY = R - X, M(Y) <= gamma^beta M(R-X)^beta,
    where gamma = 2n^(2m+2), alpha = m/(m-1) > beta = (m+1)/m > 1, and
    by estimating
      script-F_K(R) <= M(X) + M(Y) <= gamma^alpha M(dR)^alpha
        + 2^beta gamma^beta M(R)^beta
        + 2^beta gamma^(beta+alpha beta) M(dR)^(alpha beta)
        <= c N(R)^beta."
    Gap in the printed estimate.  For m = 2 one has alpha = 2,
    beta = 3/2 and beta + alpha beta = 9/2 > 4.  If n >= 2 and
    M(dR) = N(R) is close to 1, the third term exceeds c N(R)^beta,
    since 2^(3/2) gamma^(9/2) > 9 gamma^4 for gamma = 2n^6 >= 128.
    The observation itself holds: 4.2.10 applied to dR, a cycle of
    dimension m - 1, gives the constant gamma' = 2n^(2m) instead of
    gamma, and with gamma' the third term is at most 4 gamma^4 N(R)^beta
    (for m = 2 it is 2^(3/2) gamma^(3/2) gamma'^3 M(dR)^3 <= 64 n^21
    N(R)^beta <= 4 gamma^4 N(R)^beta).  This file proves the resulting
    numerical inequality, with m = k + 2, a = M(dR), b = M(R),
    gamma' = [isoperimetric_4_2_10_constant] (k+1) and gamma =
    [isoperimetric_4_2_10_constant] (k+2); for m = 1 the estimate is
    gamma^2 N(R)^2 <= c N(R)^2. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals ring lra.
From Federer Require Import RealPower RealPowerExponentOrder RealPowerSumBound
  RealPowerNaturalHausdorff RealPowerContinuity
  BoundaryRectifiabilityIsoperimetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section IndecomposableCurrentArithmetic.
Variable R : realType.
Variable n : nat.
Local Notation g d := (@isoperimetric_4_2_10_constant R n d).

(** Source for [indecomposable_constant_zero]: gamma = 2 n^(2m+2) = 0
    when n = 0, Federer 4.2.10, p. 408; supporting arithmetic for
    4.2.25, p. 420. *)
Lemma indecomposable_constant_zero d : n = 0%N -> g d = 0.
Proof.
by move=> ->; rewrite /isoperimetric_4_2_10_constant expr0n addn2 /= mulr0.
Qed.

(** Source for [indecomposable_constant_ge1]: gamma = 2 n^(2m+2) >= 1
    when n >= 1, Federer 4.2.10, p. 408; supporting arithmetic for
    4.2.25, p. 420. *)
Lemma indecomposable_constant_ge1 d : (0 < n)%N -> 1 <= g d.
Proof.
move=> hn; rewrite /isoperimetric_4_2_10_constant.
have h1 : 1 <= n%:R ^+ (2 * d + 2) :> R by apply: exprn_ege1; rewrite ler1n.
lra.
Qed.

(** Source for [indecomposable_constant_ge0]: gamma = 2 n^(2m+2) >= 0,
    Federer 4.2.10, p. 408. *)
Lemma indecomposable_constant_ge0 d : 0 <= g d.
Proof.
rewrite /isoperimetric_4_2_10_constant; apply: mulr_ge0=> //.
exact: exprn_ge0.
Qed.

(** Source for [indecomposable_constant_mono]: 2 n^(2m) <= 2 n^(2m+2)
    when n >= 1: the constant of 4.2.10, p. 408, for cycles of
    dimension m - 1 is at most the one for dimension m. *)
Lemma indecomposable_constant_mono d : (0 < n)%N -> g d <= g d.+1.
Proof.
move=> hn; rewrite /isoperimetric_4_2_10_constant; apply: ler_wpM2l=> //.
apply: ler_weXn2l; first by rewrite ler1n.
by rewrite leq_add2r leq_mul2l leqnSn orbT.
Qed.

(** Source for [indecomposable_div_le]: p/q <= r/s when p s <= r q
    and q, s > 0; supporting arithmetic for the exponents alpha and
    beta of 4.2.25, p. 421. *)
Lemma indecomposable_div_le (p q r s : R) :
  0 < q -> 0 < s -> p * s <= r * q -> p / q <= r / s.
Proof.
move=> hq hs h; rewrite ler_pdivrMr // mulrAC ler_pdivlMr //.
Qed.

(** Source for [indecomposable_exponents]: Federer 4.2.25, p. 421,
    "alpha = m/(m-1) > beta = (m+1)/m > 1", with m = k + 2; also
    alpha <= 2 and alpha >= 1. *)
Lemma indecomposable_exponents k :
  [/\ 0 < k.+3%:R / k.+2%:R :> R, 1 <= k.+3%:R / k.+2%:R :> R,
    k.+3%:R / k.+2%:R <= k.+2%:R / k.+1%:R :> R,
    k.+2%:R / k.+1%:R <= 2 :> R & 1 <= k.+2%:R / k.+1%:R :> R].
Proof.
have hx : 0 <= k%:R :> R := ler0n R k.
rewrite -!natr1.
have h1 : 0 < k%:R + 1 :> R by lra.
have h2 : 0 < k%:R + 1 + 1 :> R by lra.
split.
- by apply: divr_gt0=> //; lra.
- by rewrite ler_pdivlMr // mul1r; lra.
- apply: indecomposable_div_le=> //.
  have e : (k%:R + 1 + 1) * (k%:R + 1 + 1) -
      (k%:R + 1 + 1 + 1) * (k%:R + 1) = 1 :> R by ring.
  lra.
- by rewrite ler_pdivrMr //; lra.
- by rewrite ler_pdivlMr // mul1r; lra.
Qed.

(** Source for [indecomposable_exponent_product]: alpha beta =
    (m+1)/(m-1) for m = k + 2, Federer 4.2.25, p. 421. *)
Lemma indecomposable_exponent_product k :
  k.+2%:R / k.+1%:R * (k.+3%:R / k.+2%:R) = k.+3%:R / k.+1%:R :> R.
Proof.
have h2 : k.+2%:R != 0 :> R by rewrite pnatr_eq0.
by rewrite mulrC mulrA divfK.
Qed.

(** Source for [indecomposable_power_le_square]: x^p <= x^2 for x >= 1
    and p <= 2, supporting the estimate of 4.2.25, p. 421. *)
Lemma indecomposable_power_le_square (x p : R) :
  1 <= x -> p <= 2 -> real_power x p <= x ^+ 2.
Proof.
move=> hx hp.
rewrite -real_power_two; last by lra.
exact: real_power_exponent_order_above_one hx hp.
Qed.

(** Source for [indecomposable_power_small]: a^q <= t^p for
    0 <= a <= t <= 1 and 0 < p <= q, supporting the estimate of
    4.2.25, p. 421, where N(R) < 1. *)
Lemma indecomposable_power_small (a t p q : R) :
  0 <= a -> a <= t -> t <= 1 -> 0 < p -> p <= q ->
  real_power a q <= real_power t p.
Proof.
move=> ha hat ht1 hp hpq.
have hq : 0 < q := lt_le_trans hp hpq.
apply: le_trans (real_power_monotone ha hat hq) _.
apply: real_power_exponent_order_below_one=> //.
exact: le_trans ha hat.
Qed.

(** Source for [indecomposable_observation_arithmetic_one]: Federer
    4.2.25, p. 421, case m = 1: "script-F_K(R) <= M(Y) <= gamma^beta
    N(R)^beta", with beta = 2 and gamma^2 <= c = 9 gamma^4. *)
Lemma indecomposable_observation_arithmetic_one (b : R) : 0 <= b ->
  real_power (g 1%N * b) (2%:R / 1%:R) <=
    9 * g 1%N ^+ 4 * real_power b (2%:R / 1%:R).
Proof.
move=> hb; rewrite divr1.
have hg := indecomposable_constant_ge0 1.
rewrite !real_power_two ?mulr_ge0 //.
have hgg : g 1%N ^+ 2 <= 9 * g 1%N ^+ 4.
  case: (posnP n)=> [hn|hn].
    by rewrite (indecomposable_constant_zero 1 hn) !exprS !mul0r mulr0.
  have h1 := indecomposable_constant_ge1 1 hn.
  have h24 : g 1%N ^+ 2 <= g 1%N ^+ 4 by apply: ler_weXn2l.
  have h4 : 0 <= g 1%N ^+ 4 := exprn_ge0 4 hg.
  lra.
rewrite exprMn; apply: ler_wpM2r; first exact: exprn_ge0.
exact: hgg.
Qed.

(** Source for [indecomposable_observation_term]: Federer 4.2.25,
    p. 421, the third term of the estimate, 2^beta gamma^beta
    (gamma' M(dR))^(alpha beta) <= 4 gamma^4 N(R)^beta, with m = k + 2,
    gamma' = 2n^(2m) and gamma = 2n^(2m+2); for m = 2 (k = 0) the
    exponent alpha beta is 3 and the bound is 64 n^21 <= 64 n^24, for
    m >= 3 the exponent alpha beta = (m+1)/(m-1) is at most 2. *)
Lemma indecomposable_observation_term k (a t : R) :
  (0 < n)%N -> 0 <= a -> a <= t -> t <= 1 ->
  real_power 2 (k.+3%:R / k.+2%:R) *
    (real_power (g k.+2) (k.+3%:R / k.+2%:R) *
    (real_power (g k.+1) (k.+2%:R / k.+1%:R * (k.+3%:R / k.+2%:R)) *
     real_power a (k.+2%:R / k.+1%:R * (k.+3%:R / k.+2%:R))))
  <= 4 * (g k.+2 ^+ 4 * real_power t (k.+3%:R / k.+2%:R)).
Proof.
move=> hn ha hat ht1.
have [hb0 hb1 hba ha2 ha1] := indecomposable_exponents k.
have hg1 := indecomposable_constant_ge1 k.+1 hn.
have hg2 := indecomposable_constant_ge1 k.+2 hn.
have hg12 := indecomposable_constant_mono k.+1 hn.
have hg10 : 0 <= g k.+1 by lra.
have hg20 : 0 <= g k.+2 by lra.
have hg24 : g k.+2 ^+ 2 <= g k.+2 ^+ 4 by apply: ler_weXn2l.
have hg12s : g k.+1 ^+ 2 <= g k.+2 ^+ 2 by apply: lerXn2r; rewrite ?nnegrE.
have hrt := real_power_nonnegative t (k.+3%:R / k.+2%:R).
have h2be0 := real_power_nonnegative (2 : R) (k.+3%:R / k.+2%:R).
have halbe : k.+3%:R / k.+2%:R <=
    k.+2%:R / k.+1%:R * (k.+3%:R / k.+2%:R) :> R.
  exact: ler_peMl (ltW hb0) ha1.
have hat3 := indecomposable_power_small ha hat ht1 hb0 halbe.
have h2be : real_power (2 : R) (k.+3%:R / k.+2%:R) <= 4.
  have h12 : (1 : R) <= 2 by rewrite ler1n.
  have h22 := indecomposable_power_le_square h12 (le_trans hba ha2).
  have h4 : (2 : R) ^+ 2 <= 4 by rewrite expr2; lra.
  exact: le_trans h22 h4.
case: k hb0 hb1 hba ha2 ha1 hg1 hg2 hg12 hg10 hg20 hg24 hg12s hrt h2be0
  halbe hat3 h2be=> [|k] hb0 hb1 hba ha2 ha1 hg1 hg2 hg12 hg10 hg20 hg24
  hg12s hrt h2be0 halbe hat3 h2be.
- (* m = 2: alpha = 2, beta = 3/2, alpha beta = 3 *)
  have eab : 2%:R / 1%:R * (3%:R / 2%:R) = 3%:R :> R.
    by rewrite divr1 mulrCA divff ?mulr1 // pnatr_eq0.
  rewrite eab in hat3 *.
  rewrite real_power_natural_exponent //.
  have eg1 : g 1%N = 2 * n%:R ^+ 4 by [].
  have eg2 : g 2%N = 2 * n%:R ^+ 6 by [].
  have hn1 : 1 <= n%:R :> R by rewrite ler1n.
  have hn0 : 0 <= n%:R :> R by lra.
  have h8 : 0 <= 8 * n%:R ^+ 9 :> R.
    by apply: mulr_ge0=> //; exact: exprn_ge0.
  have hroot : real_power 2 (3%:R / 2%:R) * real_power (g 2%N) (3%:R / 2%:R)
      <= 8 * n%:R ^+ 9.
    have h2g : 0 <= 2 * g 2%N by apply: mulr_ge0.
    rewrite -real_power_product //.
    have hX := real_power_nonnegative (2 * g 2%N) (3%:R / 2%:R).
    have h02 : (0 : R) < 2 by [].
    rewrite -(real_power_order_embedding hX h8 h02).
    have h32 : (0 : R) < 3%:R / 2%:R by apply: divr_gt0; rewrite ltr0n.
    rewrite real_power_positive_iterate //.
    have e3 : 3%:R / 2%:R * 2 = 3%:R :> R.
      by rewrite divfK // pnatr_eq0.
    rewrite e3 real_power_natural_exponent // real_power_two // eg2.
    have e : (2 * (2 * n%:R ^+ 6)) ^+ 3 = (8 * n%:R ^+ 9) ^+ 2 :> R.
      by ring.
    by rewrite e.
  have hpow : 8 * n%:R ^+ 9 * g 1%N ^+ 3 <= 4 * g 2%N ^+ 4.
    rewrite eg1 eg2.
    have e1 : 8 * n%:R ^+ 9 * (2 * n%:R ^+ 4) ^+ 3 =
      64 * n%:R ^+ 21 :> R by ring.
    have e2 : 4 * (2 * n%:R ^+ 6) ^+ 4 = 64 * n%:R ^+ 24 :> R by ring.
    rewrite e1 e2; apply: ler_wpM2l=> //.
    by apply: ler_weXn2l.
  have hg13 : 0 <= g 1%N ^+ 3 := exprn_ge0 3 hg10.
  rewrite mulrA mulrA.
  have hstep : real_power 2 (3%:R / 2%:R) * real_power (g 2%N) (3%:R / 2%:R)
      * g 1%N ^+ 3 * real_power a 3%:R <=
      8 * n%:R ^+ 9 * g 1%N ^+ 3 * real_power t (3%:R / 2%:R).
    have hx1 : 0 <= real_power 2 (3%:R / 2%:R) *
        real_power (g 2%N) (3%:R / 2%:R) * g 1%N ^+ 3.
      apply: mulr_ge0=> //; apply: mulr_ge0; exact: real_power_nonnegative.
    exact: ler_pM hx1 (real_power_nonnegative a 3%:R)
      (ler_wpM2r hg13 hroot) hat3.
  apply: le_trans hstep _.
  rewrite [X in _ <= X]mulrA.
  by apply: ler_wpM2r.
- (* m >= 3: alpha beta <= 2 *)
  have hab2 : k.+3%:R / k.+2%:R * (k.+4%:R / k.+3%:R) <= 2 :> R.
    rewrite indecomposable_exponent_product.
    rewrite ler_pdivrMr ?ltr0n // -!natr1.
    have hx : 0 <= k%:R :> R := ler0n R k.
    lra.
  have hg1p := le_trans (indecomposable_power_le_square hg1 hab2) hg12s.
  have hg2p : real_power (g k.+3) (k.+4%:R / k.+3%:R) <= g k.+3 ^+ 2.
    apply: indecomposable_power_le_square=> //.
    exact: le_trans hba ha2.
  have hp := @real_power_nonnegative R.
  have hx2 := mulr_ge0 (hp (g k.+2) (k.+3%:R / k.+2%:R * (k.+4%:R / k.+3%:R)))
    (hp a (k.+3%:R / k.+2%:R * (k.+4%:R / k.+3%:R))).
  have h3 := ler_pM (hp _ _) (hp _ _) hg1p hat3.
  have h4 := ler_pM (hp _ _) hx2 hg2p h3.
  have e4 : g k.+3 ^+ 4 * real_power t (k.+4%:R / k.+3%:R) =
      g k.+3 ^+ 2 * (g k.+3 ^+ 2 * real_power t (k.+4%:R / k.+3%:R)).
    by rewrite mulrA -exprD.
  rewrite e4.
  exact: ler_pM h2be0 (mulr_ge0 (hp _ _) hx2) h2be h4.
Qed.

(** Source for [indecomposable_observation_arithmetic]: Federer 4.2.25,
    p. 421, the estimate "M(X) + M(Y) <= ... <= c N(R)^beta" for
    m = k + 2, with a = M(dR), b = M(R), M(X) <= (gamma' a)^alpha and
    M(Y) <= (gamma (b + (gamma' a)^alpha))^beta, where gamma' = 2n^(2m)
    is the constant of 4.2.10 for the cycle dR of dimension m - 1
    (correction of the printed proof, see the file header). *)
Lemma indecomposable_observation_arithmetic k (a b : R) :
  0 <= a -> 0 <= b -> a + b <= 1 ->
  real_power (g k.+1 * a) (k.+2%:R / k.+1%:R) +
  real_power (g k.+2 * (b + real_power (g k.+1 * a) (k.+2%:R / k.+1%:R)))
    (k.+3%:R / k.+2%:R)
  <= 9 * g k.+2 ^+ 4 * real_power (a + b) (k.+3%:R / k.+2%:R).
Proof.
move=> ha hb hab.
have [hb0 hb1 hba ha2 ha1] := indecomposable_exponents k.
set al := k.+2%:R / k.+1%:R in hba ha2 ha1 *.
set be := k.+3%:R / k.+2%:R in hb0 hb1 hba *.
have hal0 : 0 < al by lra.
have hal0' : al != 0 by rewrite gt_eqF.
have hbe0' : be != 0 by rewrite gt_eqF.
have hrt := real_power_nonnegative (a + b) be.
case: (posnP n)=> [hn|hn].
  rewrite (indecomposable_constant_zero k.+1 hn)
    (indecomposable_constant_zero k.+2 hn) !mul0r.
  by rewrite !real_power_zero_base // addr0 !exprS !mul0r mulr0 mul0r.
set t := a + b in hrt *.
have ht0 : 0 <= t by rewrite /t; lra.
have hat : a <= t by rewrite /t; lra.
have hbt : b <= t by rewrite /t; lra.
have hg1 := indecomposable_constant_ge1 k.+1 hn.
have hg2 := indecomposable_constant_ge1 k.+2 hn.
have hg12 := indecomposable_constant_mono k.+1 hn.
set g1 := g k.+1 in hg1 hg12 *.
set g2 := g k.+2 in hg2 hg12 *.
have hg10 : 0 <= g1 by lra.
have hg20 : 0 <= g2 by lra.
have hg24 : g2 ^+ 2 <= g2 ^+ 4 by apply: ler_weXn2l.
have hg12s : g1 ^+ 2 <= g2 ^+ 2 by apply: lerXn2r; rewrite ?nnegrE.
have hg2s0 : 0 <= g2 ^+ 2 := exprn_ge0 2 hg20.
have hg240 : 0 <= g2 ^+ 4 := exprn_ge0 4 hg20.
(* first term: (gamma' a)^alpha <= gamma^4 t^beta *)
set u := real_power (g1 * a) al.
have hu0 : 0 <= u := real_power_nonnegative _ _.
have hT1 : u <= g2 ^+ 4 * real_power t be.
  rewrite /u real_power_product //.
  apply: ler_pM; [exact: real_power_nonnegative|
    exact: real_power_nonnegative| |].
    apply: le_trans (indecomposable_power_le_square hg1 ha2) _.
    exact: le_trans hg12s hg24.
  exact: indecomposable_power_small ha hat hab hb0 hba.
(* second term: (gamma (b + u))^beta <= 2^beta (A + B) *)
have hS : real_power (g2 * (b + u)) be <=
    real_power 2 be * (real_power (g2 * b) be + real_power (g2 * u) be).
  rewrite mulrDr; apply: real_power_sum_bound=> //; exact: mulr_ge0.
have h2be : real_power 2 be <= 4.
  have h12 : (1 : R) <= 2 by rewrite ler1n.
  have h22 := indecomposable_power_le_square h12 (le_trans hba ha2).
  have h4 : (2 : R) ^+ 2 <= 4 by rewrite expr2; lra.
  exact: le_trans h22 h4.
have h2be0 := real_power_nonnegative 2 be.
have hA : real_power 2 be * real_power (g2 * b) be <=
    4 * (g2 ^+ 4 * real_power t be).
  apply: ler_pM=> //; first exact: real_power_nonnegative.
  rewrite real_power_product //.
  apply: ler_pM; [exact: real_power_nonnegative|
    exact: real_power_nonnegative| |].
    apply: le_trans (indecomposable_power_le_square hg2 _) hg24.
    exact: le_trans hba ha2.
  exact: real_power_monotone hb hbt hb0.
have hga : 0 <= g1 * a := mulr_ge0 hg10 ha.
have hu : real_power u be = real_power g1 (al * be) * real_power a (al * be).
  by rewrite /u real_power_positive_iterate // real_power_product.
have halbe : be <= al * be.
  exact: ler_peMl (ltW hb0) ha1.
have hat3 : real_power a (al * be) <= real_power t be.
  exact: indecomposable_power_small ha hat hab hb0 halbe.
have hB : real_power 2 be * real_power (g2 * u) be <=
    4 * (g2 ^+ 4 * real_power t be).
  rewrite real_power_product // hu.
  exact: indecomposable_observation_term hn ha hat hab.
have hsum : real_power 2 be *
    (real_power (g2 * b) be + real_power (g2 * u) be) <=
    4 * (g2 ^+ 4 * real_power t be) + 4 * (g2 ^+ 4 * real_power t be).
  by rewrite mulrDr; apply: lerD.
have hfin := le_trans hS hsum.
lra.
Qed.
End IndecomposableCurrentArithmetic.
