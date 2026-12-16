(** Menne (2012), Lemma 6.1 at zeta = 1. Sum the weak
    convolution estimates for the level bands. The gradient
    costs are additive because the bands are disjoint. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ring.
From Federer Require Import RealPower RealPowerSuccessor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section InterpolationEndpointSummation.
Variables (R : realType) (I : finType).
Variables (q C G : R) (band : I -> R) (cost : I -> R).

Theorem menne_6_1_endpoint_band_sum :
  1 <= q -> 0 <= C -> 0 <= G -> (forall i, 0 <= band i /\ 0 <= cost i) ->
  (forall i, band i <= C*cost i) -> \sum_i cost i <= G ->
  \sum_i real_power (band i) q <= real_power (C*G) q.
Proof.
move=> q1 C0 G0 positive weak total.
have q0 := lt_le_trans ltr01 q1.
have scaled_nonnegative i : 0 <= C*cost i := mulr_ge0 C0 (positive i).2.
have scaled_total : \sum_i (C*cost i) <= C*G.
  rewrite -mulr_sumr.
  exact: (@ler_wpM2l R C C0 _ _ total).
have G_bound i : C*cost i <= C*G.
  apply: le_trans _ scaled_total.
  by rewrite (bigD1 i) //= lerDl; apply: sumr_ge0=> j _; exact: scaled_nonnegative.
case: (ltP 1 q)=> [more|one].
2: have -> : q = 1 by apply/eqP; rewrite eq_le one q1.
2: rewrite real_power_one_exponent ?mulr_ge0 //.
2: apply: le_trans _ scaled_total; by apply: ler_sum=> i _; rewrite real_power_one_exponent ?(positive i).1.
have gap : 0 < q-1 by rewrite subr_gt0.
have expand (x : R) : 0 <= x -> real_power x q = x*real_power x (q-1).
  move=> x0.
  have h := @real_power_positive_successor R x (q-1) x0 gap.
  by rewrite subrK mulrC in h.
have point i : real_power (band i) q <= (C*cost i)*real_power (C*G) (q-1).
  apply: le_trans (@real_power_monotone R _ _ _ (positive i).1 (weak i) q0) _.
  rewrite (expand _ (scaled_nonnegative i)).
  exact: (@ler_wpM2l R _ (scaled_nonnegative i) _ _
    (@real_power_monotone R _ _ _ (scaled_nonnegative i) (G_bound i) gap)).
have estimate : \sum_i real_power (band i) q <= \sum_i ((C*cost i)*real_power (C*G) (q-1)).
  by apply: ler_sum=> i _; exact: point.
rewrite -mulr_suml in estimate.
apply: le_trans estimate _.
rewrite (expand _ (mulr_ge0 C0 G0)).
exact: (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ scaled_total).
Qed.

End InterpolationEndpointSummation.

Section InterpolationEndpointDyadicPower.
Variables (R : realType) (a q : R).
Local Notation level j := (a*(2:R)^+j).

Lemma menne_6_1_endpoint_dyadic_power (u : R) j :
  0 < q -> 0 <= u -> u <= level j.+1 ->
  real_power u q <= real_power (level 1%N) q +
    \sum_(i < j) (if level i.+1 < u then real_power (level i.+2) q else 0).
Proof.
move=> q0 u0; elim: j=> [|j ih].
- rewrite big_ord0 addr0=> bounded.
  exact: (@real_power_monotone R _ _ _ u0 bounded q0).
rewrite big_ord_recr /= => bounded.
case: (ltP (level j.+1) u)=> [higher|lower].
- apply: le_trans (@real_power_monotone R _ _ _ u0 bounded q0) _.
  rewrite addrA lerDr.
  apply: addr_ge0 (real_power_nonnegative _ _) _.
  apply: sumr_ge0=> i _; by case: ifP=> _; [exact: real_power_nonnegative|rewrite lexx].
by rewrite addr0; exact: ih lower.
Qed.

End InterpolationEndpointDyadicPower.
