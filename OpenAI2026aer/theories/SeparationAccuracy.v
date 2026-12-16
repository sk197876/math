(** OpenAI (2026), Proposition 4.3. A simultaneous
    threshold for the two local estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  CountThreshold SeparationEnvelope SeparationDepth SeparationFixed.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationAccuracy.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


(** Source for [aer_separation_accuracy]: blueprint
    ct:new-matching and eq:ct:cell-density. Both applications
    of Lemma 2.5 and the application of Lemma 2.7 use one
    smallness threshold, independent of the ball. *)
Lemma aer_separation_accuracy (h loss t0 tc : R) (q m : nat) :
  0 < t0 -> 0 < tc ->
  exists a : R, 0 < a /\ forall e, 0 <= e -> e <= a ->
    [ /\ 0 <= e <= t0, e/h <= 1/4, loss*e/h*(1+q%:R) <= 1/4 &
       2^+m*e <= tc ].
Proof.
move=> tp cp.
have fourth : (0:R) < 1/4 by lra.
have [r [rp first]] := aer_count_threshold h^-1 fourth.
have [s [sp second]] := aer_count_threshold (loss/h*(1+q%:R)) fourth.
have [u [up third]] := aer_count_threshold ((2:R)^+m) cp.
exists (Num.min (Num.min t0 r) (Num.min s u)); split.
- by rewrite !lt_min tp rp sp up.
move=> e en; rewrite !le_min=> /andP[/andP[et er] /andP[es eu]].
split; first by apply/andP.
- by rewrite mulrC; exact (ltW (first e en er)).
- have eqn : loss*e/h*(1+q%:R) = loss/h*(1+q%:R)*e by ring.
  by rewrite eqn; exact (ltW (second e en es)).
exact (ltW (third e en eu)).
Qed.

Local Notation env := (@aer_separation_envelope R).
Local Notation floorR := (@aer_separation_bottom R).
Local Notation j := (@aer_separation_depth R).

(** Source for [aer_separation_accuracy_uniform]: blueprint
    eq:ct:cell-density and eq:ct:small-envelope. A single
    lower bound on b suffices for all levels. *)
Theorem aer_separation_accuracy_uniform (D h loss t0 tc : R) (q m : nat) :
  0 <= D -> 0 < t0 -> 0 < tc ->
  exists B : R, 0 <= B /\
  forall (N J b T : R) i u,
    let e := D*env J T i u in
    0 <= N -> 0 <= J -> 1 <= T ->
    16+J*(20*N+7)+2*2 <= L T -> (L T)^+201 <= b -> b <= T ->
    B <= b -> (i <= 2*j N T+4)%N -> floorR b T/T^+4 <= u ->
    [ /\ 0 <= e <= t0, e/h <= 1/4, loss*e/h*(1+q%:R) <= 1/4 &
      2^+m*e <= tc ].
Proof.
move=> dn tp cp.
have [a [ap ok]] := @aer_separation_accuracy h loss t0 tc q m tp cp.
exists (D/a); split; first exact (divr_ge0 dn (ltW ap)).
move=> N J b T i u e nn jn t1 high poly bt small idx low.
apply: ok; first exact (mulr_ge0 dn (ltW (real_exponential_positive laws _))).
exact (@aer_separation_fixed_per_volume R J T D N b a i u nn jn dn ap t1
  high poly bt small idx low).
Qed.
End SeparationAccuracy.
