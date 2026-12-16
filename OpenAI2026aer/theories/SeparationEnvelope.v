(** OpenAI (2026), Proposition 4.3. Bounds for the
    envelopes at all generations of the recursion. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationDepth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SeparationEnvelope.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


(** Source for [aer_separation_epsilon]: blueprint
    eq:ct:recursion-parameters. *)
Definition aer_separation_epsilon (t : R) := (L t)^+60 / t.

(** Source for [aer_separation_bottom]: blueprint
    eq:ct:recursion-parameters. Here d = exp(-t). *)
Definition aer_separation_bottom (b t : R) := E (-t/2+3*b).

(** Source for [aer_separation_envelope]: blueprint
    eq:ct:recursion-parameters. We use its logarithm in the proof. *)
Definition aer_separation_envelope (J t : R) (i : nat) (r : R) :=
  E (J*i.+1%:R*L t - t - (2+aer_separation_epsilon t)*L r).

Local Notation eps := aer_separation_epsilon.
Local Notation floorR := aer_separation_bottom.
Local Notation env := aer_separation_envelope.
Local Notation j := (@aer_separation_depth R).

(** Source for [aer_separation_powers_identity]: blueprint
    eq:ct:recursion-parameters. This identifies the exponential
    with the product of the three factors there. *)
Lemma aer_separation_powers_identity (J t : R) i r :
  0 < t -> 0 < r ->
  env J t i r = pow t (J*i.+1%:R)*E (-t)*pow r (-2-eps t).
Proof.
move=> tp rp.
rewrite /env (real_power_positive_base _ tp) (real_power_positive_base _ rp)
  -!(real_exponential_add laws).
by congr (E _); ring.
Qed.

(** Source for [aer_separation_enlargement]: blueprint
    eq:ct:small-envelope. It suffices that the logarithm dominates
    the fixed constants. The exponent K accounts for a polynomial
    loss in the number or the size of the steps. *)
Lemma aer_separation_enlargement (N J K x y : R) :
  0 <= N -> 0 <= J -> 0 <= K ->
  16 + J*(20*N+7) + 2*K <= x -> y <= 20*N*x + 7 ->
  [ /\ 1 <= x, J*y*x <= x^+60, (2*K+12)*x <= x^+60 &
       16*x^+60 <= x^+201 ].
Proof.
move=> np jp kp big ys.
have pos : 0 <= J*(20*N+7) by nra.
have x1 : 1 <= x by lra.
have xp := le_trans ler01 x1.
have p2 := ler_weXn2l x1 (ltac:(by []) : (2 <= 60)%N).
have p3 := ler_weXn2l x1 (ltac:(by []) : (3 <= 60)%N).
have p4 := ler_weXn2l x1 (ltac:(by []) : (61 <= 201)%N).
split=> //.
- apply: le_trans _ p3.
  have hy : y <= (20*N+7)*x by nra.
  have jx : J*(20*N+7) <= x by lra.
  have p := le_trans (ler_wpM2l jp hy)
    (ltac:(rewrite mulrA; exact (ler_wpM2r xp jx)) :
      J*((20*N+7)*x) <= x*x).
  by rewrite !exprS expr0 mulr1 mulrA; exact (ler_wpM2r xp p).
- apply: le_trans _ p2.
  rewrite expr2; exact (ler_wpM2r xp (ltac:(by lra) : 2*K+12 <= x)).
apply: le_trans _ p4.
rewrite [leRHS]exprS.
exact (ler_wpM2r (exprn_ge0 60 xp) (ltac:(by lra) : 16 <= x)).
Qed.

(** Source for [aer_separation_logarithms]: blueprint
    eq:ct:small-envelope and eq:ct:motion-budget. The same lower
    bound on the radius gives both inequalities. *)
Lemma aer_separation_logarithms (b t x u a k e v : R) :
  0 < b -> 0 <= x -> 16*u <= b -> a <= u -> (2*k+12)*x <= u ->
  0 <= k -> 0 <= e -> e <= 1 -> e*t = u ->
  -t/2+3*b-4*x <= v ->
  a-t-(2+e)*v < -2*b /\ 2*k*x+2*v+(a-t-(2+e)*v) < -t+b.
Proof.
move=> bp xp ub au ku kp ep e1 et rv.
have en := ler_wpM2l ep rv.
have ex := ler_wpM2r xp e1.
have eb := mulr_ge0 ep (ltW bp).
have kx := mulr_ge0 kp xp.
by split; nra.
Qed.

(** Source for [aer_separation_small]: blueprint
    eq:ct:small-envelope and eq:ct:motion-budget. The bound
    holds from the first generation to four indices beyond
    twice the last generation. *)
Theorem aer_separation_small (N J K b t : R) (i : nat) (r : R) :
  0 <= N -> 0 <= J -> 0 <= K -> 1 <= t ->
  16+J*(20*N+7)+2*K <= L t -> (L t)^+201 <= b -> b <= t ->
  (i <= 2*j N t+4)%N -> floorR b t / t^+4 <= r ->
  [ /\ 0 < eps t <= 1, 0 < r, env J t i r < E (-2*b) &
       (pow t K * r)^+2 * env J t i r < E (-t+b) ].
Proof.
move=> np jp kp t1 big poly bt idx low.
have tp := lt_le_trans ltr01 t1.
have ht := (andP (aer_separation_depth_bounds np t1)).2.
have bound : (i.+1%:R:R) <= 20*N*L t + 7.
  have hi : (i%:R:R) <= (2*j N t+4)%:R by rewrite ler_nat.
  rewrite natrD natrM in hi.
  by rewrite -natr1; lra.
have [x1 a k p] := aer_separation_enlargement np jp kp big bound.
have xp := lt_le_trans ltr01 x1.
have ep : 0 < eps t by exact (divr_gt0 (exprn_gt0 _ xp) tp).
have e1 : eps t <= 1.
  rewrite /eps ler_pdivrMr // mul1r.
  exact (le_trans (ler_weXn2l x1 (ltac:(by []) : (60 <= 201)%N)) (le_trans poly bt)).
have et : eps t * t = (L t)^+60 by rewrite /eps divfK // gt_eqF.
have bp := lt_le_trans (exprn_gt0 _ xp) poly.
have pos := exprn_gt0 4 tp.
have rp := lt_le_trans (divr_gt0 (real_exponential_positive laws _) pos) low.
have lr : -t/2 + 3*b - 4*L t <= L r.
  rewrite -real_exponential_order (real_exponential_logarithm laws rp)
    (real_exponential_add laws) real_exponential_negative_inverse
    real_exponential_natural_multiple (real_exponential_logarithm laws tp).
  exact low.
have [env1 env2] := @aer_separation_logarithms b t (L t) ((L t)^+60)
  (J*i.+1%:R*L t) K (eps t) (L r) bp (ltW xp) (le_trans p poly) a k kp
  (ltW ep) e1 et lr.
split=> //; first by apply/andP.
- by rewrite /env ltNge real_exponential_order -ltNge.
rewrite (real_power_positive_base _ tp) -[r in (_*r)^+2](real_exponential_logarithm laws rp)
  -(real_exponential_add laws) -real_exponential_natural_multiple
  /env -(real_exponential_add laws) ltNge real_exponential_order -ltNge.
by rewrite mulrDr mulrA; lra.
Qed.
End SeparationEnvelope.
