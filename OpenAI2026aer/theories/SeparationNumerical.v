(** OpenAI (2026), Proposition 4.3. The constants
    chosen before the working chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  ContactBad.

From Federer Require Import EuclideanBallVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationNumerical.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variable m : nat.
Local Notation coeff := (@aer_contact_ball_constant R m).
Local Notation vol := (@euclidean_unit_ball_volume R m).

(** Source for [aer_separation_descent_constants]: blueprint
    eq:ct:recursion-parameters, eq:ct:nearhit-scalar and
    eq:ct:bad-tail. The height of the density envelope
    absorbs the lower bound for the Gaussian on a ball. *)
Lemma aer_separation_descent_constants (P : R) :
  exists D N J : R,
    [ /\ 1 <= D, 2 <= N, 0 <= J, 4*N* m%:R+1 <= J &
      [ /\ 4* m%:R+1 <= J, 2^+m*2 <= coeff*D & P+1 <= N ] ].
Proof.
pose D := Num.max 1 (2^+m*2/coeff).
pose N := Num.max 2 (P+1).
pose J := Num.max (4*N* m%:R+1) (4* m%:R+1).
have d1 : 1 <= D by rewrite le_max lexx.
have n2 : 2 <= N by rewrite le_max lexx.
have np : P+1 <= N by rewrite le_max lexx orbT.
have j1 : 4*N* m%:R+1 <= J by rewrite le_max lexx.
have j2 : 4* m%:R+1 <= J by rewrite le_max lexx orbT.
have jn : 0 <= J by have := ler0n R m; lra.
have price : 2^+m*2 <= coeff*D.
  have cp := @aer_contact_ball_constant_pos R m.
  by rewrite [coeff*D]mulrC -ler_pdivrMr // le_max lexx orbT.
by exists D,N,J; split=> //; split.
Qed.

(** Source for [aer_separation_configuration_exponent]:
    blueprint lt:config and eq:ct:bottom-sup. Fix the
    exponent of the support estimate before the radius. *)
Lemma aer_separation_configuration_exponent :
  exists beta : R, [ /\ 0 < beta, beta < 1/2 & m%:R*beta < 1 ].
Proof.
have mn := ler0n R m.
pose d := 4*(m%:R+1:R).
have dp : 0 < d by rewrite /d; lra.
exists (1/d); split; first by rewrite divr_gt0.
- by rewrite ltr_pdivrMr // /d; lra.
by rewrite mulrA mulr1 ltr_pdivrMr // mul1r /d; lra.
Qed.

(** Source for [aer_separation_fraction]: blueprint
    eq:ct:majority-overlap. This choice is independent
    of the exponent in the final estimate. *)
Lemma aer_separation_fraction (A : R) :
  0 < A ->
  exists d : R, 0 < d /\ forall delta, 0 < delta <= d ->
    delta <= 1/2 /\ 2*(A*vol)*4^+m*delta < A^-1*vol.
Proof.
move=> ap.
pose K := 2*(A*vol)*4^+m.
pose h := A^-1*vol.
have vp := (euclidean_unit_ball_volumeE R m).2.
have kp : 0 < K := mulr_gt0 (mulr_gt0 (ltr0n R 2) (mulr_gt0 ap vp))
  (exprn_gt0 m (ltr0n R 4)).
have hp : 0 < h := mulr_gt0 (ltac:(by rewrite invr_gt0) : 0 < A^-1) vp.
exists (Num.min (1/2) (h/2/K)); split.
- by rewrite lt_min !divr_gt0.
move=> delta /andP[_ dd]; rewrite le_min in dd.
move/andP: dd=> [le bound]; split=> //.
rewrite ler_pdivlMr // in bound.
rewrite mulrC; apply: (le_lt_trans bound); change (is_true (h/2 < h)); by lra.
Qed.
End SeparationNumerical.
