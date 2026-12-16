(** OpenAI (2026), Proposition 4.3. Choice of a
    common lower bound for the logarithmic parameter. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationEnvelope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationFullRates.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Local Notation sep := (@aer_separation_scale R).
Local Notation rb := (@aer_separation_bottom R).

(** Source for [aer_separation_floor_upper]: blueprint
    eq:ct:recursion-parameters and eq:ct:small-envelope.
    Choose the exponent one half in the subpower bound. *)
Lemma aer_separation_floor_upper (t b : R) :
  1 <= t -> 16 <= L t -> b <= pow t (1/2) -> b <= t /\ rb b t / t^+2 <= 1.
Proof.
move=> t1 high sub.
have tp : 0 < t by lra.
have identity : (pow t (1/2))^+2 = t.
  rewrite (real_power_positive_base _ tp) expr2 -(real_exponential_add laws).
  rewrite -[RHS](real_exponential_logarithm laws tp); congr (E _); by field.
have cap : 6*b <= t.
  have six : 6 <= pow t (1/2).
    rewrite (real_power_positive_base _ tp).
    have := real_exponential_tangent laws (1/2*L t); by lra.
  have hi := ler_wpM2r (real_power_nonnegative t ((1:R)/2)) six.
  rewrite -expr2 identity in hi; exact (le_trans (ler_wpM2l (ler0n R 6) sub) hi).
split; first by lra.
have floor0 : rb b t <= 1.
  by rewrite -[leRHS](real_exponential_zero laws) real_exponential_order; lra.
by rewrite ler_pdivrMr ?exprn_gt0 // mul1r; apply: le_trans floor0 _; rewrite exprn_ege1.
Qed.

(** Source for [aer_separation_full_rates]: blueprint
    eq:ct:recursion-parameters and eq:ct:small-envelope. A single
    lower bound on t ensures all three lower bounds
    needed in the descent. *)
Theorem aer_separation_full_rates (d : nat) (H : R) :
  (0 < d)%N ->
  exists t0 : R, 1 < t0 /\
  forall t, t0 <= t ->
    let b := sep d t in
    [ /\ 4 <= L t, H <= L t, L t <= t, L t <= b &
      [ /\ (L t)^+201 <= b, b <= t & rb b t / t^+2 <= 1 ] ].
Proof.
move=> dp.
have [r [rp law]] := @aer_separation_choice R d (1/2) dp (ltac:(by rewrite divr_gt0)).
pose a := Num.max 16 H.
pose t0 := Num.max r (E a).
have rt : r <= t0 by rewrite le_max lexx.
have lo : E a <= t0 by rewrite le_max lexx orbT.
exists t0; split; first exact (lt_le_trans rp rt).
move=> t large b.
have tp : 0 < t := lt_trans ltr01 (lt_le_trans rp (le_trans rt large)).
have [low _ _ _ up] := law t (le_trans rt large).
have bound : a <= L t.
  by rewrite -real_exponential_order (real_exponential_logarithm laws tp);
    exact (le_trans lo large).
rewrite /a ge_max in bound; move/andP: bound=> [four hh].
have x1 : 1 <= L t by lra.
have t1 := ltW (lt_le_trans rp (le_trans rt large)).
have [bt small] := @aer_separation_floor_upper t b t1 four
  (up t (lexx _) (ltac:(by lra))).
have x4 : 4 <= L t by lra.
have xb : L t <= b.
  have cmp := ler_weXn2l x1 (ltac:(by []) : (1 <= 201)%N).
  by rewrite expr1 in cmp; exact (le_trans cmp low).
have xt := le_trans xb bt.
by split=> //.
Qed.
End SeparationFullRates.
