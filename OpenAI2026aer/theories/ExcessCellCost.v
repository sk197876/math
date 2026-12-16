(** OpenAI (2026), Lemmas 5.1 and 5.2.
    The loss on balls in the scalar estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessCellCost.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation rate := (@aer_signed_rate R).
Variables (m : nat) (T F : R).
Local Notation delta := (E (-(F^+2))).
Local Notation tol := (E (-(F^+2/2))).

(** Source for [aer_excess_cell_cost]: blueprint eq:ex:maximiser-bounds.
    Use the threshold on the ball of radius twice T times
    the current scale. The smaller radius is s/(40T). *)
Theorem aer_excess_cell_cost (B : R) :
    0 < T -> L T <= F -> 0 < B -> L (B^-1) <= F ->
    L 80 <= F -> 8*(m%:R+1) <= F ->
    B^-1 * (80*T^+2)^+m * delta <= tol.
Proof.
move=> tp high bp b1 c1 large.
have binv : 0 < B^-1 by rewrite invr_gt0.
have cp : (0:R) < 80 by rewrite ltr0n.
have eqn : 80*T^+2 = E (L 80+2*L T).
  by rewrite (real_exponential_add laws) real_exponential_natural_multiple
    (real_exponential_logarithm laws tp) (real_exponential_logarithm laws cp).
rewrite eqn -real_exponential_natural_multiple
  -[B^-1](real_exponential_logarithm laws binv)
  -!(real_exponential_add laws) real_exponential_order.
have mn := ler0n R m.
have fn : 0 <= F by lra.
have step := ler_wpM2r fn large.
have le := ler_wpM2l mn high.
have le0 := ler_wpM2l mn c1.
by nra.
Qed.

(** Source for [aer_excess_cell_small]: blueprint eq:ex:maximiser-bounds. *)
Lemma aer_excess_cell_small (e : R) :
    4 <= F -> 0 < e -> e^-1 <= F -> 0 < tol <= e.
Proof.
move=> fp ep high; rewrite (real_exponential_positive laws) /=.
rewrite real_exponential_negative_inverse -[leRHS]invrK
  (lef_pV2 (real_exponential_positive laws _) (ltac:(by rewrite invr_gt0) : 0 < e^-1)).
by have := real_exponential_tangent laws (F^+2/2); nra.
Qed.

(** Source for [aer_excess_cell_radius]: blueprint eq:ex:maximiser-bounds. *)
Theorem aer_excess_cell_radius (s : R) :
    let h := s/(40*T) in
    0 < s -> 1 <= T ->
    [ /\ 0 < h, 20*h*(1+T) <= s, 20*h <= s, s <= T*s &
      2*T*s = (80*T^+2)*h ].
Proof.
move=> h sp t1.
have tp := lt_le_trans ltr01 t1.
have dn := mulr_gt0 (ltac:(by rewrite ltr0n) : (0:R) < 40) tp.
have hp : 0 < h := divr_gt0 sp dn.
have eqn : 40*T*h = s by rewrite /h mulrC divfK ?gt_eqF.
have up : 20*h*(1+T) <= s.
  rewrite -eqn; have cmp := ler_wpM2r (ltW hp) t1; nra.
have lo : 20*h <= s.
  apply: (le_trans _ up); apply: (ler_peMr (mulr_ge0 (ler0n R 20) (ltW hp))).
  by rewrite lerDl (ltW tp).
split=> //; first exact (ler_peMl (ltW sp) t1).
by rewrite -[s in LHS]eqn; ring.
Qed.

(** Source for [aer_excess_cell_room]: blueprint eq:ex:future.
    If the envelope has not yet reached the terminal level
    then its permitted dilations include the whole ball. *)
Lemma aer_excess_cell_room (t b : R) :
    1 <= T -> 4 <= F -> L T <= F/2 ->
    t+F < b -> 2*T*E t <= E b.
Proof.
move=> t1 fp le tb.
have tp := lt_le_trans ltr01 t1.
have two : (0:R) < 2 by rewrite ltr0n.
have hi : L 2 <= 1.
  by have := real_exponential_tangent laws (L 2);
    rewrite (real_exponential_logarithm laws two); lra.
rewrite -[2 in leLHS](real_exponential_logarithm laws two)
  -[T](real_exponential_logarithm laws tp)
  -!(real_exponential_add laws) real_exponential_order.
by lra.
Qed.
End ExcessCellCost.
