(** OpenAI (2026), Proposition 5.4. The comparison off a reset. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.


Section ExcessRising.
Variable R : realType.
Variables (I D H f dU error K u p h : R).
Local Notation drift := ((u+h)*(K*I)-2*h*I-dU-(u+p)*f).

(** Source for [aer_excess_rising]: blueprint
    eq:ex:barrier-derivative. The exponential part of the
    envelope grows faster than the error terms. The estimate
    retains the sign of a negative source. *)
Theorem aer_excess_rising :
    0 < I -> 0 <= D -> H <= D -> f+D <= 2*I ->
    dU <= 2*D+(10*H+error) -> error <= I ->
    10 <= K -> 16 <= u -> -3 <= p -> -1/8 <= h <= 1/8 ->
    (p <= 0 \/ (0 <= p /\ f <= error /\ p*error <= I)) ->
    0 < drift.
Proof.
move=> ip dn edge source up small large big pn /andP[hl hh] alternative.
have pi := ltW ip.
have un : 0 <= u by lra.
have bonus : 16*I <= u*I := ler_wpM2r pi big.
have hn : 0 <= u+h by lra.
have bn : 0 <= u+p-12 by lra.
have cost : (u+p-12)*f <= 2*(u*I).
  case: alternative=> [p1|[p1 [cap high]]].
  - have bound : u+p-12 <= u by lra.
    have pos := mulr_ge0 (ler0n R 2) pi.
    have le := le_trans (ler_wpM2l bn (ltac:(by lra) : f <= 2*I))
      (ler_wpM2r pos bound).
    by rewrite [u*(2*I)]mulrCA in le.
  have le : f <= I := le_trans cap small.
  have part := ler_wpM2l (ltac:(by lra) : 0 <= u-12) le.
  have rest := le_trans (ler_wpM2l p1 cap) high.
  have eqn : (u+p-12)*f = (u-12)*f+p*f by ring.
  by rewrite eqn; rewrite mulrBl in part; lra.
have paid := ler_wpM2l hn (ler_wpM2r pi large).
rewrite [(u+h)*(10*I)]mulrCA [(u+h)*I]mulrDl in paid.
have le := ler_wpM2r pi hl.
have id0 : (u+p-12)*f = (u+p)*f-12*f by ring.
by rewrite id0 in cost; rewrite -[2*h*I]mulrA; lra.
Qed.
End ExcessRising.
