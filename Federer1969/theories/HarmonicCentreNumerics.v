(** Federer (1969), 5.2.5, pp. 539–540. Bound the
    finite factorial sum in the centre estimate and
    turn the resulting derivative growth into a
    factorial times an exponential. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
From Federer Require Import RealExponentialUP RealExponentialSealed FactorialExponentialBound
  HarmonicFactorialSumBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [harmonic_self_power_monotone]: supporting
    the coefficient replacement in Federer 5.2.5, p. 539.
    The larger natural base may be zero only when both
    bases are zero. *)
Lemma harmonic_self_power_monotone (R : realType) (m n : nat) :
  (m <= n)%N -> (m%:R : R)^+m <= (n%:R : R)^+n.
Proof.
case: n=> [|n].
  by rewrite leqn0=> /eqP ->.
move=> hmn.
have hm : (0 <= m%:R :> R) by rewrite ler0n.
have hn : (0 <= n.+1%:R :> R) by rewrite ler0n.
have hNat : (m%:R : R) <= n.+1%:R by rewrite ler_nat.
apply: le_trans (lerXn2r m hm hn hNat) _.
apply: ler_weXn2l => //.
by rewrite ler1n.
Qed.

(** Source for [harmonic_centre_factorial_sum_bound]: the
    sum in the second bound of Federer 5.2.5, p. 539,
    is bounded by e times the common coefficient after
    increasing each radius-independent factor. *)
Lemma harmonic_centre_factorial_sum_bound (R : realType) (N : nat)
    (A : R) (u : 'I_N.+1 -> R) :
  0 <= A -> (forall i, u i <= A*((i`!)%:R)^-1) ->
  \sum_i u i <= A*(@RealExponential.exponential R 1).
Proof.
move=> hA hU.
have hSum : \sum_i u i <= \sum_(i < N.+1) A*((i`!)%:R)^-1.
  by apply: ler_sum=> i _; exact: hU.
rewrite -big_distrr in hSum.
exact: (le_trans hSum (ler_wpM2l hA (@harmonic_reciprocal_factorial_sum R N))).
Qed.

(** Source for [harmonic_exponential_natural]: the natural
    powers of e in the factorial growth calculation of
    Federer 5.2.5, p. 540. *)
Lemma harmonic_exponential_natural (R : realType) (n : nat) :
  @RealExponential.exponential R n%:R = (@RealExponential.exponential R 1)^+n.
Proof.
elim: n=> [|n ih].
- by rewrite expr0 (real_exponential_zero (RealExponential.laws R)).
- have hCast : (n.+1%:R : R) = n%:R+1 by rewrite -addn1 natrD.
  by rewrite hCast (real_exponential_add (RealExponential.laws R)) ih exprS mulrC.
Qed.

(** Source for [harmonic_factorial_exponential_bound]:
    the first scalar inequality in the last paragraph of
    Federer 5.2.5, p. 540. The degree-n term of the positive
    exponential sum at n gives n^n <= n! e^n. *)
Lemma harmonic_factorial_exponential_bound (R : realType) (n : nat) :
  (n%:R : R)^+n <= (n`!%:R : R)*(@RealExponential.exponential R 1)^+n.
Proof.
have h0 : (0 <= n`!%:R :> R) by rewrite ler0n.
have hP : (0 < n`!%:R :> R) by rewrite ltr0n fact_gt0.
have hTerm : ((n`!)%:R : R)^-1*(n%:R)^+n <=
    \sum_(i < n.+1) ((i`!)%:R : R)^-1*(n%:R)^+i.
  rewrite big_ord_recr /= lerDr.
  apply: sumr_ge0=> i _.
  by rewrite mulr_ge0 ?invr_ge0 ?exprn_ge0 ?ler0n.
have h := le_trans hTerm (@harmonic_exponential_taylor_lower R n n%:R (ler0n R n)).
have hScale := ler_wpM2l h0 h.
by rewrite mulrA mulfV ?gt_eqF // mul1r harmonic_exponential_natural in hScale.
Qed.

(** Source for [harmonic_shifted_factorial_bound]: the
    second scalar inequality in the last paragraph of
    Federer 5.2.5, p. 540. The binomial bound gives the
    exact base 2e in the derivative growth estimate. *)
Lemma harmonic_shifted_factorial_bound (R : realType) (N q : nat) :
  (((N+q)%N)%:R : R)^+(N+q) <=
    (2*(@RealExponential.exponential R 1))^+(N+q)*(N`!)%:R*(q`!)%:R.
Proof.
have hnq : (N <= N+q)%N := leq_addr _ _.
have hBin := @bin_fact (N+q)%N N hnq.
rewrite addKn in hBin.
have hFactor : ((((N+q)%N)`!)%:R : R) <= (2:R)^+(N+q)*(N`!)%:R*(q`!)%:R.
  rewrite -hBin !natrM mulrA -natrX.
  apply: ler_wpM2r; first by rewrite ler0n.
  apply: ler_wpM2r; first by rewrite ler0n.
  by rewrite ler_nat; exact: binomial_power_two_bound.
apply: le_trans (@harmonic_factorial_exponential_bound R (N+q)%N) _.
pose e := @RealExponential.exponential R 1.
have he : 0 <= e := ltW (real_exponential_positive (RealExponential.laws R) 1).
have h := ler_wpM2r (exprn_ge0 (N+q)%N he) hFactor.
rewrite exprMn -/e.
have hEq : (2:R)^+(N+q)*(N`!)%:R*(q`!)%:R*e^+(N+q) =
  ((2:R)^+(N+q)*e^+(N+q))*(N`!)%:R*(q`!)%:R by ring.
by rewrite hEq in h.
Qed.
