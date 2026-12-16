(** OpenAI (2026), Lemma 2.9. The pointwise geometric error
    of Lemma 2.2 at arbitrary physical scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp reals ring lra.
From OpenAI2026aer Require Import ScaledVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussianGeometricError.
Variables (R : realType) (m : nat) (k : R).
Local Notation c := (@aer_variation_constant R m k).
Local Notation err := (@aer_variation_bound R m k).
Hypothesis kn : 0 <= k.

(** Source for [aer_gaussian_geometric_factor]: blueprint
    eq:lt:gaussian-curved. The three terms account for height,
    deviation of the coordinate derivative and size of the field. *)
Definition aer_gaussian_geometric_factor (t d l : R) :=
  4*k * t + 12*d + 2*c * l.

(** Source for [aer_gaussian_geometric_positive]: blueprint
    eq:lt:gaussian-curved. *)
Lemma aer_gaussian_geometric_positive (t d l : R) :
  0 <= t -> 0 <= d -> 0 <= l -> 0 <= aer_gaussian_geometric_factor t d l.
Proof.
move=> tn dn ln.
have cn : 0 <= c by rewrite /aer_variation_constant le_max (mulr_ge0 (ler0n R 4) kn).
by rewrite /aer_gaussian_geometric_factor !addr_ge0 ?mulr_ge0 ?ler0n.
Qed.

(** Source for [aer_gaussian_geometric_error]: blueprint lt:gaussian.
    Apply the unscaled inequality of Lemma 2.2 to the derivative
    error and use thinness there. Only the principal term requires
    the upper bound t on the height. *)
Theorem aer_gaussian_geometric_error (r e g h f w l t d U V : R) :
  0 <= r -> 2*k*r <= 1 -> r <= t ->
  0 <= e -> r^+2 + h^+2 <= w ->
  0 <= f -> f <= 2 * l*U -> 0 <= d -> 0 <= U -> 0 <= V ->
  g <= U + (6*d*U + 4*V) ->
  err r e g h f <= aer_gaussian_geometric_factor t d l * (U*(e+w)) + 8*(V*(e+w)).
Proof.
move=> rn thin rt en weight fn size dn un vn deriv.
have wn := le_trans (addr_ge0 (sqr_ge0 _) (sqr_ge0 _)) weight.
have ew : e <= e+w by rewrite lerDl.
have pos := addr_ge0 en wn.
have ak := mulr_ge0 (ler0n R 4) kn.
have low := aer_variation_lower_order m kn en weight.
have cf : 1/2+2 * m%:R*k^+3+3*Num.sqrt (m%:R : R)*k^+2 <= c.
  by rewrite /aer_variation_constant le_max lexx orbT.
have cn : 0 <= c by rewrite /aer_variation_constant le_max ak.
have last := le_trans (ler_wpM2r fn (le_trans low (ler_wpM2r pos cf)))
  (ler_wpM2l (mulr_ge0 cn pos) size).
have tx : 4*k*r <= 2.
  have le := ler_wpM2l (ler0n R 2) thin.
  by rewrite mulr1 !mulrA -natrM in le.
have first := ler_pM (mulr_ge0 ak rn) en (ler_wpM2l ak rt) ew.
have rest := ler_pM (mulr_ge0 ak rn) en tx ew.
have rem := addr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 6) dn) un)
  (mulr_ge0 (ler0n R 4) vn).
rewrite /aer_variation_bound.
apply: (le_trans (lerD (ler_wpM2l (mulr_ge0 (mulr_ge0 ak rn) en) deriv) last)).
rewrite mulrDr.
apply: (le_trans (lerD (lerD (ler_wpM2r un first) (ler_wpM2r rem rest)) (lexx _))).
rewrite /aer_gaussian_geometric_factor.
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End GaussianGeometricError.
