(** Federer (1969), 5.2.14, pp. 552–554: the constants of the proof
    and the elementary inequalities between them. The numbers
    Delta_1, ..., Delta_7, epsilon and Gamma are determined by m, n,
    c, M, delta and the number gamma of 5.2.13, p. 551, as in the
    proof of 5.2.14; in the present formulation gamma is replaced by
    max{gamma, 1}, which also satisfies the conclusion of 5.2.13. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra ring.
From Federer Require Import EuclideanBallVolume RealPower
  HarmonicHolderCoefficients.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [federer_5_2_14_gamma1]: the number gamma of Federer
    5.2.13, p. 551, enlarged to max{gamma, 1}. *)
Definition federer_5_2_14_gamma1 (R : realType) (gamma : R) : R :=
  Num.max gamma 1.

(** Source for [federer_5_2_14_Delta1]: the coefficient of |Df|_{b,R}
    in the bound for h_delta(zeta) in Federer 5.2.14, p. 553. *)
Definition federer_5_2_14_Delta1 (R : realType) (m : nat) : R :=
  real_power 2 (m%:R / 2) / Num.sqrt (euclidean_unit_ball_volume R m).

(** Source for [federer_5_2_14_Delta2]: the coefficient of mu in the
    bound for h_delta(zeta) in Federer 5.2.14, p. 553. *)
Definition federer_5_2_14_Delta2 (R : realType) (m : nat) : R :=
  real_power 2 (m%:R / 2) + 1.

(** Source for [federer_5_2_14_epsilon]: the number epsilon of Federer
    5.2.14, p. 552, chosen so that the contribution of mu to the final
    bound is at most mu / 2. *)
Definition federer_5_2_14_epsilon (R : realType) (m : nat)
    (delta gamma : R) : R :=
  (2 * real_power 2 (m%:R / 2 + delta) * federer_5_2_14_gamma1 gamma *
    federer_5_2_14_Delta2 R m)^-1.

(** Source for [federer_5_2_14_Delta3]: the constant of the third
    inequality of 5.2.5, p. 538, with p = 1, as used in Federer
    5.2.14, p. 553. *)
Definition federer_5_2_14_Delta3 (R : realType) (m : nat) (c M : R) : R :=
  2 * harmonic_holder_prefactor m m.+1 (Num.sqrt (M / c)).

(** Source for [federer_5_2_14_Delta4]: the coefficient of |Df|_{b,R}
    in the bound for the A(b) harmonic remainder in Federer 5.2.14,
    p. 553. *)
Definition federer_5_2_14_Delta4 (R : realType) (m : nat)
    (c M delta gamma : R) : R :=
  federer_5_2_14_Delta3 m c M *
    (1 + 2 ^+ m.+1 / c * federer_5_2_14_epsilon m delta gamma).

(** Source for [federer_5_2_14_Delta5]: the coefficient of
    R^(m/2+delta) h_delta(Omega) in the bound for the A(b) harmonic
    remainder in Federer 5.2.14, p. 553. *)
Definition federer_5_2_14_Delta5 (R : realType) (m : nat) (c M : R) : R :=
  federer_5_2_14_Delta3 m c M * (2 ^+ m.+1 / c) *
    Num.sqrt (euclidean_unit_ball_volume R m).

(** Source for [federer_5_2_14_Delta6]: the coefficient of |Df|_{b,R}
    in the inequality before the absorption of mu / 2 in Federer
    5.2.14, p. 554. *)
Definition federer_5_2_14_Delta6 (R : realType) (m : nat)
    (c M delta gamma : R) : R :=
  federer_5_2_14_Delta1 R m +
    real_power 3 (m%:R / 2 + delta) * federer_5_2_14_Delta4 m c M delta gamma.

(** Source for [federer_5_2_14_Delta7]: the coefficient of
    R^(m/2+delta) h_delta(Omega) in the inequality before the
    absorption of mu / 2 in Federer 5.2.14, p. 554. *)
Definition federer_5_2_14_Delta7 (R : realType) (m : nat)
    (c M delta gamma : R) : R :=
  federer_5_2_14_gamma1 gamma +
    real_power 3 (m%:R / 2 + delta) * federer_5_2_14_Delta5 m c M.

(** Source for [federer_5_2_14_Gamma]: the number Gamma of Federer
    5.2.14, p. 552. *)
Definition federer_5_2_14_Gamma (R : realType) (m : nat)
    (c M delta gamma : R) : R :=
  2 * Num.max (federer_5_2_14_Delta6 m c M delta gamma)
    (federer_5_2_14_Delta7 m c M delta gamma).

Section Federer5214Arithmetic.
Variable R : realType.

(** Source for [federer_5_2_14_zeta_arithmetic]: the computation of
    the bound for h_delta(zeta) in Federer 5.2.14, p. 553, where
    t = (2d)^delta, q = d^(m/2), p2 = 2^(m/2) and
    (2d)^(m/2+delta) = p2 q t. *)
Lemma federer_5_2_14_zeta_arithmetic (hA w N1 N2 eps t q p2 sa L mu0 : R) :
  0 < t -> 0 < q -> 0 < p2 -> 0 < sa -> 0 <= w -> 0 <= hA -> 0 <= eps ->
  0 <= N1 -> t * hA <= eps -> N1 <= (L / sa + mu0) / q ->
  N2 <= mu0 / (p2 * q * t) * w ->
  hA * w * N1 + eps * N2 <=
    eps * (p2 / sa * L + (p2 + 1) * mu0) / (p2 * q * t) * w.
Proof.
move=> ht hq hp2 hsa hw hhA heps hN1 htA hN1b hN2b.
have hA' : hA <= eps / t by rewrite ler_pdivlMr // mulrC.
have h1 : hA * w * N1 <= eps / t * w * ((L / sa + mu0) / q).
  apply: ler_pM=> //; first exact: mulr_ge0.
  exact: ler_wpM2r.
have h2 : eps * N2 <= eps * (mu0 / (p2 * q * t) * w) := ler_wpM2l heps hN2b.
apply: le_trans (lerD h1 h2) _.
rewrite le_eqVlt; apply/orP; left; apply/eqP; field.
by rewrite !gt_eqF.
Qed.

(** Source for [federer_5_2_14_final_arithmetic]: the computation
    leading to the inequality
    (R - r)^(m/2+delta) h_delta[Df|B(b,r)] <= mu/2 + Delta_6 |Df|_{b,R}
    + Delta_7 R^(m/2+delta) h_delta(Omega) in Federer 5.2.14, p. 554,
    with p = d^(m/2+delta), t2 = 2^(m/2+delta), t3 = 3^(m/2+delta)
    and K0 = R^(m/2+delta). *)
Lemma federer_5_2_14_final_arithmetic
    (t2 t3 p g1 D1 D2 D3 L mu0 hO K0 cc sa eps : R) :
  0 < t2 -> 0 < p -> 0 < g1 -> 1 <= D2 -> 0 <= D1 -> 0 <= D3 -> 0 <= L ->
  0 <= mu0 -> 0 <= hO -> 0 <= t3 -> t3 <= t2 * t2 -> t3 * p <= K0 ->
  eps = (2 * t2 * g1 * D2)^-1 ->
  t3 * p * (g1 * (eps * (D1 * L + D2 * mu0) / (t2 * p) + hO) +
    D3 * p^-1 * (L + cc * (eps * L + sa * K0 * hO))) <=
  mu0 / 2 + (D1 + t3 * (D3 * (1 + cc * eps))) * L +
    (g1 + t3 * (D3 * cc * sa)) * (K0 * hO).
Proof.
move=> ht2 hp hg1 hD2 hD1 hD3 hL hmu hhO ht3 ht3t2 ht3K heps.
have hD20 : 0 < D2 := lt_le_trans ltr01 hD2.
set u := t3 / (t2 * t2).
have hu0 : 0 <= u by rewrite /u divr_ge0 // mulr_ge0 // ltW.
have hu1 : u <= 1 by rewrite /u ler_pdivrMr ?mulr_gt0 // mul1r.
have hE : t3 * p * (g1 * (eps * (D1 * L + D2 * mu0) / (t2 * p) + hO) +
    D3 * p^-1 * (L + cc * (eps * L + sa * K0 * hO))) =
  u * (D1 * L / D2 + mu0) / 2 + t3 * p * g1 * hO +
    t3 * D3 * (L + cc * (eps * L + sa * K0 * hO)).
  by rewrite heps /u; field; rewrite !gt_eqF.
rewrite hE.
have hq : D1 * L / D2 <= D1 * L.
  by rewrite ler_pdivrMr // ler_peMr // mulr_ge0.
have hq0 : 0 <= D1 * L / D2 by rewrite divr_ge0 // ?mulr_ge0 // ltW.
have h1 : u * (D1 * L / D2 + mu0) <= D1 * L / D2 + mu0.
  by rewrite ler_piMl // addr_ge0.
have h2 := ler_wpM2l hhO (ler_wpM2l (ltW hg1) ht3K).
lra.
Qed.
End Federer5214Arithmetic.
