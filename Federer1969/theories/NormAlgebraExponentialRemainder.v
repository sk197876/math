(** Federer (1969), 5.4.11, p. 633. The absolute bound on the
    terms outside the diagonal of the finite Cauchy product. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring lra.
From Federer Require Import AlgebraUP DividedBinomial RealNormUP.
From Federer Require Import FactorialSeriesGeometricBound
  NormAlgebraExponentialSeries AlgebraExponentialRectangles.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExponentialRemainder.
Variables (R : realType) (A : algebra R) (N : A -> R) (hN : is_real_norm N).
Hypothesis hM : forall x y, N (alg_mul A x y) <= N x * N y.
Local Notation mul := (alg_mul A).
Local Notation dp := (@divided_power R A).
Local Notation S := (@norm_algebra_exponential_partial R A).
Local Notation q := ((1:R)/2).

(** Source for [norm_algebra_exponential_fast_bound]:
    5.4.11, p. 633. The addition identity in the opening paragraph. This
    supporting majorant gives a summable bound for the product terms near
    the boundary of the triangle. *)
Lemma norm_algebra_exponential_fast_bound (x : A) :
  exists C : R, 0 <= C /\ forall n, N (dp x n) <= q^+n * q^+n * C.
Proof.
have hx := real_seminorm_nonnegative hN.1 x.
have ht : 0 <= 2 * N x by rewrite mulr_ge0 ?ler0n.
have [B [hB hBnd]] := factorial_series_geometric_bound ht.
pose u := N (alg_one A).
have hu : 0 <= u := real_seminorm_nonnegative hN.1 _.
exists (B*u); split; first exact (mulr_ge0 hB hu).
move=> n.
have hCancel : q^+n * 2^+n = 1.
  rewrite -exprMn div1r (mulVf (lt0r_neq0 (ltr0n R 2))).
  exact: expr1n.
have hScale : q^+n * ((2 * N x)^+n / (n`!)%:R) = (N x)^+n / (n`!)%:R.
  have he : (2 * N x)^+n = 2^+n * (N x)^+n by rewrite exprMn.
  by rewrite he !mulrA hCancel mul1r.
apply: le_trans (@norm_algebra_divided_power_bound R A N hN hM x (N x) n hx (lexx _)) _.
rewrite -hScale.
have hBound := ler_wpM2r hu (ler_wpM2l (exprn_ge0 n (divr_ge0 ler01 (ler0n R 2))) (hBnd n)).
by move: hBound; rewrite !mulrA.
Qed.

(** Source for [algebra_exponential_geometric_prefix]:
    5.4.11, p. 633. The addition identity in the opening paragraph. This
    supporting estimate bounds the geometric prefixes used to sum the
    majorants. *)
Lemma algebra_exponential_geometric_prefix n : \sum_(j < n) q^+j <= 2.
Proof.
have h n' : \sum_(j < n') q^+j = 2-2*q^+n'.
  elim: n'=> [|j ih]; first by rewrite big_ord0 expr0 mulr1 subrr.
  rewrite big_ord_recr /= ih exprS; lra.
rewrite h lerBlDr lerDl.
by rewrite mulr_ge0 ?ler0n ?exprn_ge0 ?divr_ge0 ?ler01 ?ler0n.
Qed.

(** Source for [norm_algebra_exponential_scaled_remainder]:
    5.4.11, p. 633. The addition identity in the opening paragraph. This
    supporting estimate shows that the norm of the omitted finite product
    terms decays geometrically. *)
Theorem norm_algebra_exponential_scaled_remainder (x : A) (s t : R) :
  exists C : R, 0 <= C /\ forall n,
    N (mul (S (s *: x) n.+1) (S (t *: x) n.+1) - S ((s+t) *: x) n.+1) <= q^+n * C.
Proof.
have [Cs [hs hsBound]] := norm_algebra_exponential_fast_bound (s *: x).
have [Ct [ht htBound]] := norm_algebra_exponential_fast_bound (t *: x).
have hq0 : 0 <= q by rewrite divr_ge0 ?ler01 ?ler0n.
have hq1 : q < 1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have hq n : 0 <= q^+n := exprn_ge0 n hq0.
pose C := Cs*Ct.
have hC : 0 <= C := mulr_ge0 hs ht.
exists (4*C); split; first by rewrite mulr_ge0 ?ler0n.
move=> n.
rewrite algebra_exponential_scaled_remainder.
pose B k j := if (n < k+j)%N then mul (dp (s *: x) k) (dp (t *: x) j) else 0.
pose w := q^+n * C.
have hw : 0 <= w := mulr_ge0 (hq n) hC.
have hEntry (j k : 'I_n.+1) : N (B k j) <= w * (q^+k * q^+j).
  rewrite /B.
  case: (ltnP n (k+j))=> hjk; last by rewrite (real_seminorm_zero hN.1) !mulr_ge0.
  apply: le_trans (hM _ _) _.
  have hP := ler_pM (real_seminorm_nonnegative hN.1 _) (real_seminorm_nonnegative hN.1 _)
    (hsBound k) (htBound j).
  apply: le_trans hP _.
  have he : (q^+k * q^+k * Cs) * (q^+j * q^+j * Ct) =
      (q^+k * q^+j * C) * (q^+k * q^+j) by rewrite /C; ring.
  have hQ : q^+k * q^+j <= q^+n.
    have eAdd : (n+(k+j-n))%N = (k+j)%N := subnKC (ltnW hjk).
    rewrite -exprD -eAdd exprD.
    by move: (ler_wpM2l (hq n) (exprn_ile1 (k+j-n)%N hq0 (ltW hq1))); rewrite mulr1.
  rewrite he /w.
  exact (ler_wpM2r (mulr_ge0 (hq k) (hq j)) (ler_wpM2r hC hQ)).
apply: le_trans (real_seminorm_sum hN.1 _) _.
apply: le_trans (_ : (\sum_(j < n.+1) N (\sum_(k < n.+1) B k j)) <=
    \sum_(j < n.+1) \sum_(k < n.+1) w * (q^+k * q^+j)) _.
  apply: ler_sum=> j _.
  apply: le_trans (real_seminorm_sum hN.1 _) _.
  by apply: ler_sum=>k _; exact (hEntry j k).
pose L := \sum_(i < n.+1) q^+i.
have hL0 : 0 <= L by rewrite /L sumr_ge0 //.
have hL := algebra_exponential_geometric_prefix n.+1.
have eSum : (\sum_(j < n.+1) \sum_(k < n.+1) w * (q^+k * q^+j)) = w * (L*L).
  rewrite mulrA /L big_distrr.
  apply: eq_bigr=>j _.
  rewrite big_distrr big_distrl.
  by apply: eq_bigr=>k _; rewrite mulrA.
rewrite eSum /w.
apply: le_trans (ler_wpM2l hw (ler_pM hL0 hL0 hL hL)) _.
have he : w * (2*2) = q^+n * (4*C) by rewrite /w; ring.
by rewrite he.
Qed.
End ExponentialRemainder.
