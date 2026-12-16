(** OpenAI (2026), Lemma 7.2. Errors in the radial height test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.

From OpenAI2026aer Require Import RadialWeights.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureRadialHeightCost.
Variable R : realType.

(** Source for [aer_failure_radial_defect]: blueprint eq:ce:limitidentities.
    Compare the square of the chord with the tangential trace of
    its projected half gradient. The first loss comes from the
    direction normal to the graph, and the second from the tilt. *)
Lemma aer_failure_radial_defect (rho w q z r k d e p : R) :
  0 <= rho -> 0 <= w -> 0 <= q -> 0 <= z -> 0 <= k -> 0 <= e ->
  z <= d*r -> w <= rho -> q <= 2*rho ->
  rho^+2-w^+2 <= (k*r*rho)^+2 -> w-q <= k*z*q -> q^+2-p <= e*q^+2 ->
  rho^+2-p <= (6*k*d*r+(k*r)^+2)*rho^+2 + 4*e*rho^+2.
Proof.
move=> rp wp qp zp kp ep zd wr qr first diff last.
have wpq := addr_ge0 wp qp.
have dr := le_trans zp zd.
have bound := ler_pM (mulr_ge0 kp zp) qp (ler_wpM2l kp zd) qr.
have second := ler_wpM2r wpq (le_trans diff bound).
have payment := ler_wpM2l (mulr_ge0 (mulr_ge0 kp dr)
  (mulr_ge0 (ler0n R 2) rp)) (lerD wr qr).
have third := ler_wpM2l ep (lerXn2r 2 qp (le_trans qp qr) qr).
rewrite !expr2 in first last third *; nra.
Qed.

(** Source for [aer_failure_radial_kernel]: blueprint eq:ce:limitidentities.
    For the fourth power kernel the coefficient of the outer
    annular moment is at most forty-eight times its amplitude. *)
Lemma aer_failure_radial_kernel (a r t : R) :
  0 <= a -> 0 < r -> 0 <= t -> t <= r^+2 ->
  0 <= a*(2*4)*aer_psi 3 r t*(t/r^+2) <= 48*a.
Proof.
move=> ap rp tp tr.
have /andP[lo hi] := aer_psi_bounds 3 r tp.
have c0 : 0 <= a*(2*4) by rewrite mulr_ge0 // mulr_ge0 ?ler0n.
have low := divr_ge0 tp (sqr_ge0 r).
have high : t/r^+2 <= 1 by rewrite ler_pdivrMr ?exprn_gt0 // mul1r.
apply/andP; split; first exact (mulr_ge0 (mulr_ge0 c0 lo) low).
apply: (le_trans (ler_pM (mulr_ge0 c0 lo) low (ler_wpM2l c0 hi) high)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.

(** Source for [aer_failure_radial_cost]: blueprint eq:ce:limitidentities.
    The tilt in the error need only be integrated on the disc. *)
Lemma aer_failure_radial_cost (a r t h z k d e u p : R) :
  0 <= a -> 0 <= h -> 0 <= t -> h*t <= 48*a ->
  0 <= e -> e <= u -> 0 <= z -> z <= d*r ->
  t-p <= (6*k*d*r+(k*r)^+2)*t + 4*e*t ->
  h*t*z^+2 <= h* p*z^+2 + (6*k*d*r+(k*r)^+2)*(h*t*z^+2)
                    + 192*a*d^+2*r^+2*u.
Proof.
move=> ap hp tp budget ep eu zp zd bound.
have main := ler_wpM2r (sqr_ge0 z) (ler_wpM2l hp bound).
have tilt := ler_pM (mulr_ge0 hp tp) ep budget eu.
have sq := lerXn2r 2 zp (le_trans zp zd) zd.
have rest := ler_pM (mulr_ge0 (mulr_ge0 hp tp) ep) (sqr_ge0 z) tilt sq.
rewrite !expr2 in main rest *; nra.
Qed.
End FailureRadialHeightCost.
