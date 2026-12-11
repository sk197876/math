(** Federer (1969), 5.2.3, pp. 535–536: bilinear expansion
    under localization and under a scalar cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra reals constructive_ereal lra ring.
From Federer Require Import TensorUP Bilinear BilinearNegation
  RealNormUP InnerProductUP InnerNorm SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section Cutoff.
Variable R : realType.
Variable V : lmodType R.
Variable A : S_m V R^o 2.
Local Notation a := (elliptic_form_value A).
Local Notation ha := (elliptic_form_symmetric_bilinear A).

(** Source for [elliptic_cutoff_scalar_transfer]: the scalar
    multiplication law of the energy B in Federer 5.2.3,
    p. 534, at the level of its integrand. *)
Lemma elliptic_cutoff_scalar_transfer (s : R) (u v : V) :
  a (s *: u) v = a u (s *: v).
Proof. by rewrite (bilZl ha.1) (bilZr ha.1). Qed.

(** Source for [elliptic_cutoff_energy_identity]: the second
    line of the energy computation in Federer 5.2.3, p. 536.
    The factors are w = (D phi) f, v = D f and s = phi. *)
Lemma elliptic_cutoff_energy_identity (s : R) (u v : V) :
  a (u + s *: v) (u + s *: v) =
    a u u + a v ((2 * s) *: u + (s ^+ 2) *: v).
Proof.
rewrite (bilDl ha.1) !(bilDr ha.1)
  !(bilZl ha.1) !(bilZr ha.1).
rewrite (ha.2 u v).
change (a u u + s * a v u + (s * a v u + s * (s * a v v)) =
  a u u + ((2 * s) * a v u + (s ^+ 2) * a v v)).
ring.
Qed.

(** Source for [elliptic_local_cutoff_energy_difference]: the
    local error in Federer 5.2.3, p. 535, before integrating.
    Here u is the derivative falling on the cutoff, and s*v
    is the derivative falling on the original test. *)
Lemma elliptic_local_cutoff_energy_difference
    (N : V -> R) (hN : is_real_norm N) (M s : R) (u v : V) :
  (symmetric_operator_norm hN.1 (fun r : R^o => (`|r|)%R)
    A <= M%:E)%E ->
  `|a (u + s *: v) (u + s *: v) - s ^+ 2 * a v v| <=
    M * (N u ^+ 2 + 2 * `|s| * N u * N v).
Proof.
move=> hM.
rewrite elliptic_cutoff_energy_identity (bilDr ha.1)
  !(bilZr ha.1).
change (is_true (`|a u u + ((2 * s) * a v u + s ^+ 2 * a v v) -
  s ^+ 2 * a v v| <= M * (N u ^+ 2 + 2 * `|s| * N u * N v))).
rewrite -addrA addrK.
have huu := @elliptic_form_value_bound R V N hN A M hM u u.
have hvu := @elliptic_form_value_bound R V N hN A M hM v u.
apply: le_trans (ler_normD (a u u) ((2 * s) * a v u)) _.
have hTwo : (0 <= 2 :> R) by rewrite ler0n.
rewrite !normrM (ger0_norm hTwo).
have hScaled := ler_wpM2l (mulr_ge0 (hTwo) (normr_ge0 s)) hvu.
nra.
Qed.
End Cutoff.
