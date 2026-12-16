(** OpenAI (2026), Section 5. The comparison used in the induction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import SignedStep ContactInterior
  ExcessApplication ExcessDomainScalar ExcessFixed ExcessLogSource
  ExcessHorizontal ExcessConstants ExcessRateApplication.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessUniform.
Variables (R : realType) (n m : nat) (curved : bool) (j q : nat) (k kappa : R).
Local Notation interior d := (@aer_contact_signed_interior R n m curved j d k kappa).

(** Source for [aer_excess_uniform]: blueprint ex:bands and
    pk:completion. Only the signs at smaller multiplicities
    enter the construction. The price of the scalar
    inequality and the permitted lower bound for the
    curvature price are uniform in the latter price. *)
Theorem aer_excess_uniform :
    (0 < m <= n)%N -> (2 <= j)%N -> (0 < q)%N ->
    0 <= k -> 0 < kappa -> (curved = false -> k = 0) ->
    (forall d, (0 < d < q)%N -> exists c t, interior d c t) ->
    @aer_signed_step R n m curved j q k kappa.
Proof.
move=> md jp.
case: q=> [|Q] // qp kn kp flat lower.
destruct (@aer_excess_fixed_exists R n m curved j Q.+1 qp k kappa md jp kn kp flat lower)
  as [A0 [B0 [t0 [C1 [tc [delta [d1 [Cp [Cb [Cs [ts constants]]]]]]]]]]].
pose C0 := @aer_excess_scalar_price R m Q.+1 k A0 B0.
have [a2 bn _ _ _ _] := aer_excess_fixed_rules constants.
have ap := lt_le_trans (ltr0n R 2) a2.
have one : 1 <= C0 := (@aer_excess_scalar_positive R m Q.+1 k A0 B0 (ltW ap) bn).2.
have min1 := aer_excess_fixed_cost constants.
exists C0,Cs; split=> //; split=> // Q0 order.
have q1 := le_trans min1 order.
have [C2 [c2 chart]] := @aer_excess_horizontal_exists R n m.
destruct (@aer_excess_log_constants R m Q0 C0 q1 (lt_le_trans ltr01 one))
  as [c [N0 [L0 [cp [_ [l1 [l1' [source0 path0]]]]]]]].
destruct (@aer_excess_constants_exist R n m Q.+1 k kappa A0 C1 Cb C2 L0 kn kp ap c2)
  as [tg [b [beta [p3 [g0 [C3 [M3 [h2 [C4 [d3 [k0 law0]]]]]]]]]]].
have result := @aer_excess_rate_application R n m curved j Q k kappa qp
  A0 B0 t0 C1 tc delta d1 Cp Cb Cs ts Q0 C2 c N0 L0 M3 h2 tg b beta p3 g0
  C3 C4 d3 k0 md jp kn flat kp constants law0 cp source0 path0 order c2 chart l1 l1'.
pose N := (k0+k0).+1.
have cost : (0:R) < 4^+Q*N%:R by rewrite mulr_gt0 ?exprn_gt0 ?ltr0n.
have fourth : (0:R) < 1/4 by rewrite divr_gt0 ?ltr0n.
eexists; exists (1/4),L0,(4^+Q*N%:R),N.
exact (conj l1' (conj fourth (conj l1 (conj cost result)))).
Qed.
End ExcessUniform.
