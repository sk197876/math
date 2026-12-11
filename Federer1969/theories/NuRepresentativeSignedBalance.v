(** Federer (1969), 4.2.26, p. 430. The signed integer
    coefficient of a zero-dimensional point current is reduced
    using the same balanced positive multiplicity as in positive
    degree. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra.
From Federer Require Import NuRepresentativeBalance.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [nu_signed_residue]: a representative residue of a
    signed point coefficient, Federer 4.2.26, p. 430. The even tie
    carries the orientation of the original point. *)
Definition nu_signed_residue (nu : nat) (k : int) : int :=
  if k is Posz q then nu_balanced_residue nu q
  else - nu_balanced_residue nu (absz k).

(** Source for [nu_signed_quotient]: the integer removed from the
    original signed point coefficient, Federer 4.2.26, p. 430. *)
Definition nu_signed_quotient (nu : nat) (k : int) : int :=
  if k is Posz q then Posz (nu_balanced_quotient nu q)
  else - Posz (nu_balanced_quotient nu (absz k)).

(** Source for [nu_signed_balance_laws]: the signed point coefficient
    splits into a balanced coefficient and a multiple of nu in
    Federer 4.2.26, p. 430. *)
Lemma nu_signed_balance_laws (R : realType) nu (hnu : (0 < nu)%N) k :
  let r := ((nu_signed_residue nu k)%:~R : R) in
  let q := ((nu_signed_quotient nu k)%:~R : R) in
  r + nu%:R * q = k%:~R /\ `|r| <= nu%:R / 2.
Proof.
case: k => [k|k] /=.
- split.
  + exact: (@nu_balanced_nat_reconstruct R nu hnu k).
  exact: (@nu_balanced_nat_magnitude R nu hnu k).1.
rewrite !intrN normrN.
have h := @nu_balanced_nat_reconstruct R nu hnu k.+1.
split.
- change (- ((nu_balanced_residue nu k.+1)%:~R : R) +
    nu%:R * - (nu_balanced_quotient nu k.+1)%:R = - k.+1%:R).
  lra.
exact: (@nu_balanced_nat_magnitude R nu hnu k.+1).1.
Qed.
