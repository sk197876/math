(** Federer (1969), 5.2.3, pp. 535–537: the numerical estimates
    in the proof of Gårding's inequality and in the energy bound
    for a weak solution. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [garding_local_error_absorption]: the third and fourth
    lines of the local error estimate on p. 535. Here K = N²,
    P = N⁴ alpha(m)/d, D = d/alpha(m) and w = ||theta||/epsilon. *)
Lemma garding_local_error_absorption (R : realType) (K P D w z : R) :
  0 < P -> K <= P -> K ^+ 2 = P * D ->
  K * w ^+ 2 + 2 * K * w * z <= 2 * P * w ^+ 2 + D * z ^+ 2.
Proof.
move=> hP hKP hD.
have hSq : 0 <= P * (P * w ^+ 2 + D * z ^+ 2 - 2 * K * w * z).
  have he : P * (P * w ^+ 2 + D * z ^+ 2 - 2 * K * w * z) =
            (P * w - K * z) ^+ 2.
    transitivity (P ^+ 2 * w ^+ 2 + (P * D) * z ^+ 2 -
      2 * P * w * K * z); first ring.
    rewrite -hD; ring.
  rewrite he; exact: sqr_ge0.
have hError : 0 <= P * w ^+ 2 + D * z ^+ 2 - 2 * K * w * z.
  by move: hSq; rewrite pmulr_rge0.
have hLead := ler_wpM2r (sqr_ge0 w) hKP.
lra.
Qed.

(** Source for [garding_average_coercive_bound]: the final
    inequality on p. 535 after interchanging the integrals.
    The two ball integrals contribute the factors alpha(m)
    and cancel epsilon to the power -m. *)
Lemma garding_average_coercive_bound (R : realType)
    (B A c M d P alpha epsilon u g : R) :
  B + d * g >= A ->
  A >= c * g - (c + M) *
    (2 * alpha * P * epsilon^-1 ^+ 2 * u + d * g) ->
  B + (c + M) * 2 * alpha * P * epsilon^-1 ^+ 2 * u >=
      (c - (c + M + 1) * d) * g.
Proof.
move=> hUpper hLower.
nra.
Qed.

(** Source for [elliptic_weak_quadratic_estimate]: the bound at
    the top of p. 537. The four terms on the right of the preceding
    page correspond to the cutoff energy, the cutoff paired with
    Omega, the derivative paired with Omega, and the source chi.
    Here b = t ||chi|| and v = ||f||/t. *)
Lemma elliptic_weak_quadratic_estimate (R : realType)
    (mu M a b v u : R) :
  0 <= mu -> mu <= M -> 0 <= a -> 0 <= b -> 0 <= v -> 0 <= u ->
  mu * u ^+ 2 <= M * v ^+ 2 + a * v + a * u + b * v ->
  mu * u <= a + b + Num.sqrt mu * Num.sqrt M * v.
Proof.
move=> hmu hmuM ha hb hv hu hEnergy.
have hM := le_trans hmu hmuM.
pose q := Num.sqrt mu * Num.sqrt M.
have hq : 0 <= q := mulr_ge0 (sqrtr_ge0 _) (sqrtr_ge0 _).
have hqSq : q ^+ 2 = mu * M.
  by rewrite /q exprMn !sqr_sqrtr.
have hmuQ : mu <= q.
  have hProd : mu * mu <= mu * M := ler_wpM2l hmu hmuM.
  by rewrite -(ler_sqr hmu hq) hqSq expr2.
pose p := q * v.
have hp : 0 <= p := mulr_ge0 hq hv.
have hpSq : p ^+ 2 = mu * (M * v ^+ 2).
  by rewrite /p exprMn hqSq mulrA.
have hmuV : mu * v <= p := ler_wpM2r hv hmuQ.
have hWeight := ler_wpM2l (addr_ge0 ha hb) hmuV.
have hWeighted := ler_wpM2l hmu hEnergy.
have hSquare : (mu * u) ^+ 2 <= p ^+ 2 + (a + b) * p + a * (mu * u).
  nra.
change (is_true (mu * u <= a + b + p)).
rewrite leNgt; apply/negP => hstrict.
have hpos : 0 < mu * u by lra.
have hfirst : (mu * u) * (b + p) < (mu * u) * (mu * u - a).
  rewrite ltr_pM2l //; lra.
have hsecond : (a + b + p) * (b + p) <= (mu * u) * (b + p).
  have hWeak : a + b + p <= mu * u by lra.
  exact (ler_wpM2r (addr_ge0 hb hp) hWeak).
have hthird : p ^+ 2 + (a + b) * p <= (a + b + p) * (b + p).
  have haux := mulr_ge0 hb (addr_ge0 (addr_ge0 ha hb) hp).
  nra.
have hcombined := le_lt_trans (le_trans hthird hsecond) hfirst.
nra.
Qed.

(** Source for [elliptic_weak_radius_limit]: Federer 5.2.3,
    pp. 536–537, obtains the sharp radius gap as the limit
    of the cutoff estimates. Cutoffs with derivative less
    than 1/t require t < rho-r, followed by t increasing
    to rho-r. The printed reverse inequality is corrected. *)
Lemma elliptic_weak_radius_limit (R : realType)
    (gap lhs a b q : R) :
  0 < gap -> 0 <= b -> 0 <= q ->
  (forall t : R, 0 < t -> t < gap -> lhs <= a + t * b + q / t) ->
  lhs <= a + gap * b + q / gap.
Proof.
move=> hGap hb hq hCut.
rewrite leNgt; apply/negP=> hBad.
pose rhs := a + gap * b + q / gap.
have hErr : 0 < lhs - rhs by rewrite subr_gt0.
have hqGap : 0 <= q / gap := divr_ge0 hq (ltW hGap).
pose e := (lhs - rhs) / (q / gap + 1).
have he : 0 < e.
  rewrite /e divr_gt0 //; lra.
pose t := gap / (1 + e).
have h1e : 0 < 1 + e by lra.
have ht : 0 < t by rewrite /t divr_gt0.
have htGap : t < gap.
  rewrite /t ltr_pdivrMr //; nra.
have hInv : q / t = q / gap + e * (q / gap).
  rewrite /t invfM invrK; ring.
have hTerm : t * b <= gap * b := ler_wpM2r hb (ltW htGap).
have hden : 0 < q / gap + 1 by lra.
have hErrE : e * (q / gap + 1) = lhs - rhs.
  by rewrite /e -mulrA mulVf ?mulr1 // gt_eqF.
have hBound := hCut t ht htGap.
rewrite hInv in hBound.
rewrite /rhs in hErrE.
nra.
Qed.
