(** OpenAI (2026), Proposition 4.3. Simultaneous
    choice of the large parameter. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationEnvelope SeparationFullRates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationSchedule.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Local Notation sep := (@aer_separation_scale R).
Local Notation rb := (@aer_separation_bottom R).
Local Notation c := ((1:R)/16).

Variables (d : nat) (H B B1 C C0 A N J k kappa : R).
Local Notation price := (16+J*(20*N+7)+2*2).
Local Notation step := (2*((c/16)^-1+1)*C).

(** Source for [aer_separation_schedule]: blueprint
    eq:ct:b-choice, eq:ct:recursion-parameters and
    eq:ct:small-envelope. H is the lower bound required
    in the induction. B and B1 give the accuracy in
    the two applications of the scalar estimate. *)
Definition aer_separation_schedule (t : R) :=
  let b := sep d t in
  [ /\ [ /\ 4 <= L t, H <= L t, price <= L t & L t <= t ],
       [ /\ (L t)^+201 <= b, b <= t, rb b t / t^+2 <= 1 & 2 <= b ],
       [ /\ B <= b, B1 <= b, C0 <= b & 10*(N+1)*L t <= b ],
       [ /\ step <= t, C <= t^+2 & A/C <= t ] &
       16*k*E (-(kappa*t)) <= 1 ].

(** Source for [aer_separation_schedule_exists]: blueprint
    eq:ct:b-choice and eq:ct:child-parameter. All
    constants in the schedule precede the choice of t. *)
Lemma aer_separation_schedule_exists :
  (0 < d)%N -> 0 < kappa ->
  exists t0 : R, 1 < t0 /\ forall t, t0 <= t -> aer_separation_schedule t.
Proof.
move=> dp kp.
pose s := Num.max H price.
pose a := Num.max (Num.max B B1) (Num.max C0 (10*(N+1))).
pose w := Num.max (Num.max step C) (Num.max (A/C) (16*k/kappa)).
have [t0 [tp go]] := @aer_separation_full_rates R d (Num.max s (Num.max a w)) dp.
exists t0; split=> // t large.
have [x4 all xt xb [poly bt bound]] := go t large.
rewrite /s /a /w !ge_max in all.
move/andP: all=> [/andP[high size]
  /andP[/andP[/andP[b0 b1] /andP[c0 old]] /andP[/andP[st ct] /andP[ac kt]]]].
have x1 := le_trans (ler1n R 4) x4.
have t1 := le_trans x1 xt.
have total := le_trans (ler_weXn2l x1 (ltac:(by []) : (2 <= 201)%N)) poly.
have wide := ler_wpM2r (le_trans ler01 x1) old.
rewrite expr2 in total.
have square : t <= t^+2 by rewrite expr2; exact (ler_peMl (le_trans ler01 t1) t1).
have thin : 16*k*E (-(kappa*t)) <= 1.
  have hi := le_trans kt xt.
  rewrite ler_pdivrMr // in hi.
  rewrite real_exponential_negative_inverse.
  rewrite ler_pdivrMr; last exact (real_exponential_positive laws _).
  rewrite mul1r.
  rewrite [t*kappa]mulrC in hi; apply: le_trans hi _.
  by apply: le_trans _ (real_exponential_tangent laws _); rewrite lerDr ler01.
split.
- split; [exact x4|exact high|exact size|exact xt].
- split; [exact poly|exact bt|exact bound|].
  apply: le_trans _ (le_trans x4 xb); by rewrite ler_nat.
- split; [exact (le_trans b0 xb)|exact (le_trans b1 xb)|exact (le_trans c0 xb)|
    exact (le_trans wide total)].
- split; [exact (le_trans st xt)|exact (le_trans ct (le_trans xt square))|exact (le_trans ac xt)].
exact thin.
Qed.
End SeparationSchedule.
