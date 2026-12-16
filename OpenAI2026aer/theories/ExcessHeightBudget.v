(** OpenAI (2026), Section 5.3.
    The price in the moment and radial inequalities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import ExcessGeometricTotal ExcessIntegralError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessHeightBudget.
Variable R : realType.
Variables (m n : nat) (a e q I A B d c U E D G Y T : R).
Local Notation K := (@aer_excess_geometric_constant R n).
Local Notation price := (@aer_excess_height_error R m n B d c U E D G Y T).
Local Notation cost := ((15+2*a^+2+12*n%:R+m%:R)*e*A*I).

(** Source for [aer_excess_height_budget]: blueprint
    eq:ex:moment-derivative and eq:ex:radial-bound.
    The factors d and B that multiply the moment must be
    small relative to its upper bound qI. The Hessian error
    c only multiplies the tilt. *)
Theorem aer_excess_height_budget :
    0 <= e -> e <= 1 -> 1 <= q -> 0 <= I ->
    0 <= B -> 0 <= d -> 0 <= c -> K*B*q <= e -> d*q <= e -> c <= e ->
    U <= q*I ->
    [ /\ 1 <= A, E <= (2+a^+2)*(A*I), D <= A*I,
      G <= e*(A*I) & Y <= e*(A*I) /\ T <= e*(A*I) ] ->
    price <= cost.
Proof.
move=> en e1 q1 pn bn dn cn kb ds cs uq [a1 em dm gm [ym tm]].
have kn : 0 <= K := addr_ge0 (ler0n R 60) (mulr_ge0 (ler0n R 10) (ler0n R n)).
have knb := mulr_ge0 kn bn.
have bk := le_trans (ler_peMr knb q1) kb.
have dd := le_trans (ler_peMr dn q1) ds.
have cap := ler_peMl pn a1.
have an := le_trans pn cap.
have en0 := mulr_ge0 en an.
have sn := addr_ge0 (ler0n R 2) (sqr_ge0 a).
have u0 := ler_wpM2l (addr_ge0 (mulr_ge0 (ler0n R 2) dn) knb) uq.
rewrite mulrA [(2*d+K*B)*q]mulrDl -[2*d*q]mulrA in u0.
have u1 := lerD (ler_wpM2l (ler0n R 2) ds) kb.
have up := le_trans u0 (le_trans (ler_wpM2r pn u1)
  (ler_wpM2l (addr_ge0 (mulr_ge0 (ler0n R 2) en) en) cap)).
have ep := le_trans (ler_wpM2l (addr_ge0 dn knb) em)
  (ler_wpM2r (mulr_ge0 sn an) (lerD dd bk)).
have dp := le_trans (ler_wpM2l (mulr_ge0 (ler0n R 2) cn) dm)
  (ler_wpM2r an (ler_wpM2l (ler0n R 2) cs)).
have gp := ler_wpM2l (addr_ge0 (mulr_ge0 (ler0n R 11) (ler0n R n))
  (ler0n R 2)) gm.
have yp := le_trans (ler_wpM2l knb (lerD ym tm))
  (ler_piMl (addr_ge0 en0 en0) (le_trans bk e1)).
have tp := ler_wpM2l (addr_ge0 (addr_ge0 (ler0n R m) (ler0n R n))
  (ler0n R 2)) tm.
apply: (le_trans (lerD (lerD (lerD (lerD (lerD up ep) dp) gp) yp) tp)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End ExcessHeightBudget.
