(** OpenAI (2026), Proposition 4.3. Transfer of the hit and of
    the two bounds for the envelope. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationEnvelope ContactTopDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NearHitTransfer.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variables (T J : R) (i : nat).
Local Notation g := (@aer_separation_envelope R J T i).
Local Notation d := (E (-T)).

(** Source for [aer_near_hit_floor]: blueprint
    eq:ct:contact-envelope. The density floor lies below
    every envelope at scales at most one. *)
Lemma aer_near_hit_floor v :
  1 <= T -> 0 <= J -> 0 < v -> v <= 1 -> d <= g v.
Proof.
move=> t1 jn vp v1.
have tp := lt_le_trans ltr01 t1.
have ln : 0 <= L T by rewrite -real_logarithm_one real_logarithm_order ?ltr01.
apply: (le_trans _ (@aer_contact_envelope_antitone R J T t1 i v 1 vp v1)).
rewrite /g /aer_separation_envelope real_logarithm_one mulr0 subr0
  real_exponential_order.
by rewrite lerDr mulr_ge0 ?mulr_ge0 ?ler0n.
Qed.

(** Source for [aer_near_hit_transfer]: blueprint
    eq:ct:nearhit-scalar. The estimate for the positive
    measure already includes the tilt and curvature terms.
    A hit is detected before removing the periodic images. *)
Lemma aer_near_hit_transfer (v e W B P Q C : R) :
  1 <= T -> 0 <= J -> 0 < v -> v <= 1 -> e <= 1 ->
  0 <= P -> 0 <= Q -> g v <= W -> `|W-B| <= e/4*d ->
  B <= C*(P+Q)+e/16*d ->
  g v <= W+(P+Q) /\ W <= C*(P+Q)+g v/2.
Proof.
move=> t1 jn vp v1 e1 pn qn hit gap high.
have le := aer_near_hit_floor t1 jn vp v1.
have up := le_trans (ler_norm _) gap.
have dp := real_exponential_positive laws (-T).
have pay := ler_wpM2r (ltW dp) e1.
split; first by apply: (le_trans hit); rewrite lerDl addr_ge0.
by lra.
Qed.

(** Source for [aer_near_hit_doubled]: blueprint ct:separated,
    after eq:ct:nearhit-bank. The scale 2r may pass the hit
    but lies below the top of the continuation interval. *)
Lemma aer_near_hit_doubled (s v rho C K : R) (W : R -> R) :
  1 <= T -> 0 < s -> s <= v -> 4*v <= rho -> 0 <= C -> 0 <= K ->
  (forall t, s <= t <= rho -> W t <= C*g t) ->
  forall r, v <= r <= 2*v -> K*W (2*r) <= K*C*g v.
Proof.
move=> t1 sp sv room cn kn bound r /andP[vr rv].
have vp := lt_le_trans sp sv.
have left : v <= 2*r by lra.
have it : s <= 2*r <= rho by apply/andP; split; lra.
have cmp := @aer_contact_envelope_antitone R J T t1 i v (2*r) vp left.
rewrite -[leRHS]mulrA.
exact (ler_wpM2l kn (le_trans (bound _ it) (ler_wpM2l cn cmp))).
Qed.
End NearHitTransfer.
