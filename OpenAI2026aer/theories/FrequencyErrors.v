(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables.
    A common error in the three frequency inequalities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section FrequencyErrors.
Variable R : realType.

(** Source for [aer_frequency_error_coefficient]: blueprint
    in:new-variables, before eq:in:exponentialerror. The numbers
    W, L and K are the coefficients of the normal, height and
    radial stress errors. The last argument is twice the weight
    exponent plus four. *)
Definition aer_frequency_error_coefficient (m k Q W L K p : R) :=
  2*(W+2*k)+(m+L) * p+4*k*Q+K * p.

(** Source for [aer_frequency_errors]: blueprint in:new-variables,
    eq:in:exponentialerror. Keep the two collar errors separate.
    Multiplication by the norm of the divergence multiplier
    affects only the second of them. *)
Theorem aer_frequency_errors (m k Q W L K p r d e t eta : R) :
  0 <= m -> 0 <= k -> 0 <= Q -> 0 <= W -> 0 <= L -> 0 <= K -> 0 <= p ->
  0 <= r <= 1 -> 0 <= d <= 1 -> 0 <= e -> 0 <= t ->
  e+t+aer_frequency_error_coefficient m k Q W L K p*d <= eta ->
  let eps := W*r^+2*d^+2+2*k*(d*r) in
  [ /\ e <= eta, eps <= eta, t+4*k*Q*d*r+K*r*d * p <= eta &
    2*eps+(m+L*r)*d^+2 * p <= eta ].
Proof.
move=> m0 k0 q0 w0 l0 a0 p0 /andP[r0 r1] /andP[d0 d1] e0 t0 high eps.
have rr := exprn_ile1 2 r0 r1.
have dd : d^+2 <= d by nra.
have dr : d*r <= d by rewrite -[leRHS]mulr1 ler_wpM2l.
have lr : L*r <= L by rewrite -[leRHS]mulr1 ler_wpM2l.
have wd := ler_pM (sqr_ge0 r) (sqr_ge0 d) rr dd.
rewrite mul1r in wd.
have first : eps <= (W+2*k)*d.
  rewrite /eps [leRHS]mulrDl -[W*_ * _]mulrA.
  exact: (lerD (ler_wpM2l w0 wd) (ler_wpM2l (mulr_ge0 (ler0n R 2) k0) dr)).
have next := ler_wpM2r p0 (ler_pM (addr_ge0 m0 (mulr_ge0 l0 r0))
  (sqr_ge0 d) (lerD (lexx m) lr) dd).
have left := ler_wpM2l (mulr_ge0 (mulr_ge0 (ler0n R 4) k0) q0) dr.
have right := ler_wpM2l (mulr_ge0 a0 p0) dr.
have a := mulr_ge0 (addr_ge0 w0 (mulr_ge0 (ler0n R 2) k0)) d0.
have b := mulr_ge0 (mulr_ge0 (addr_ge0 m0 l0) d0) p0.
have c := mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 4) k0) q0) d0.
have f := mulr_ge0 (mulr_ge0 a0 p0) d0.
rewrite /aer_frequency_error_coefficient in high.
split; nra.
Qed.
End FrequencyErrors.
