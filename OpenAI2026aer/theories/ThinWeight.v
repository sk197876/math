(** OpenAI (2026), Lemma 8.1.
    The two radial weights in the thin part. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.

From OpenAI2026aer Require Import RadialWeights WeightIdentity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ThinWeight.
Variable R : realType.

(** Source for [aer_thin_depth]: blueprint in:collar,
    after eq:in:thinmass. Here u is sigma squared. *)
Lemma aer_thin_depth (r rho u : R) :
  0 < r -> 0 <= u <= 1/4 -> 0 <= rho <= r -> r-rho <= 2*u*r ->
  r^+2-rho^+2 <= 16*u*rho^+2.
Proof.
move=> rp /andP[up us] /andP[p hi] low.
have half : r <= 2*rho.
  have le := ler_wpM2r (ltW rp) us; lra.
have pair : r+rho <= 2*r by lra.
have diff : 0 <= r-rho by rewrite subr_ge0.
have est := ler_pM diff (addr_ge0 (ltW rp) p) low pair.
rewrite -subr_sqr in est.
apply: (le_trans est).
have same : 2*u*r*(2*r) = 4*u*r^+2 by ring.
rewrite same.
have sq := lerXn2r 2 (ltW rp) (le_trans (ltW rp) half) half.
apply: (le_trans (ler_wpM2l (mulr_ge0 (ler0n R 4) up) sq)).
have -> : 4*u*(2*rho)^+2 = 16*u*rho^+2 by ring.
by [].
Qed.

(** Source for [aer_thin_weight]: blueprint in:collar,
    after eq:in:thinmass. The cutoff vanishes away from the
    indicated collar. The weight identity handles its outer
    boundary. *)
Theorem aer_thin_weight (p : nat) (r t u f : R) :
  (2 <= p)%N -> 0 < r -> 0 <= t -> 0 <= u ->
  f <= aer_phi p r t -> (0 < f -> r^+2-t <= 16*u*t) ->
  r^+2*f <= 16*u*(aer_psi p r t*t).
Proof.
move=> p2 rp t0 u0 phi near.
have psi := (andP (aer_psi_bounds p r t0)).1.
have wp := mulr_ge0 (ler0n R 16) u0.
case: (ltP 0 f)=> [fp|nonpos]; last first.
  apply: le_trans (mulr_ge0 wp (mulr_ge0 psi t0)).
  exact (mulr_ge0_le0 (sqr_ge0 r) nonpos).
have pb : 1 <= (2 * p%:R:R).
  have p1 : 1 <= (p%:R:R) by rewrite ler1n; exact (leq_trans (erefl true : (1 <= 2)%N) p2).
  by lra.
have bound := ler_wpM2l psi (near fp).
rewrite mulrBr (aer_radial_weight_identity t p2 rp) addrK in bound.
rewrite (mulrCA (aer_psi p r t)) in bound.
rewrite mulrC.
apply: (le_trans _ bound).
apply: (ler_wpM2r (sqr_ge0 r)).
exact (le_trans phi (ler_peMl (le_trans (ltW fp) phi) pb)).
Qed.

(** Source for [aer_thin_stress_weight]: blueprint in:collar,
    after eq:in:thinmass. Estimate the first term with the
    radial weight and the second with the tilt weight. *)
Lemma aer_thin_stress_weight (p : nat) (r t u f a b e j c : R) :
  (2 <= p)%N -> 0 < r -> 0 <= t -> 0 <= u ->
  0 <= f <= aer_phi p r t -> (0 < f -> r^+2-t <= 16*u*t) ->
  0 <= a -> 0 <= b -> 0 <= e -> 0 <= c -> j <= 2*b+c*e ->
  r^+2 * (a*f*j) <=
    32*u*(a*aer_psi p r t*t*b) + c*(r^+2*(a*aer_phi p r t*e)).
Proof.
move=> p2 rp t0 u0 /andP[f0 phi] near a0 b0 e0 c0 bound.
have rad := aer_thin_weight p2 rp t0 u0 phi near.
have pos := mulr_ge0 (sqr_ge0 r) (mulr_ge0 a0 f0).
rewrite mulrA.
apply: (le_trans (ler_wpM2l pos bound)).
rewrite mulrDr; apply: lerD.
- have est := ler_wpM2l (mulr_ge0 (ler0n R 2) (mulr_ge0 a0 b0)) rad.
  have eq1 : r^+2*(a*f)*(2*b) = 2*(a*b)*(r^+2*f) by ring.
  have eq2 : 32*u*(a*aer_psi p r t*t*b) = 2*(a*b)*(16*u*(aer_psi p r t*t)) by ring.
  by rewrite eq1 eq2.
have same : c*(r^+2*(a*aer_phi p r t*e)) = r^+2*(a*aer_phi p r t)*(c*e) by ring.
rewrite same.
exact (ler_wpM2r (mulr_ge0 c0 e0) (ler_wpM2l (sqr_ge0 r) (ler_wpM2l a0 phi))).
Qed.
End ThinWeight.
