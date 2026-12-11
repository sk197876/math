(** Giusti (2003), section 8.4, p. 274, and Theorem 10.3, p. 352.
    The tangential difference quotient preserves the zero value on
    the flat face. Multiplication by the squared cut-off preserves it,
    so the backward quotient of that product vanishes there as well. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates DifferenceQuotientBasics.
Import GRing.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section TangentialTest.
Variables (R : realType) (n : nat) (Y : lmodType R).
Local Notation X := (R_n R n.+1).
Local Notation normal := (@coordinate_head R n).
Variable e : X.
Hypothesis hE : normal e = 0.

Lemma giusti_8_4_tangential_translate x t : normal (x+t*:e) = normal x.
Proof. by rewrite linearD linearZ /= hE scaler0 addr0. Qed.

Lemma giusti_8_4_tangential_quotient_on_face (u : X -> Y) t :
  (forall x, normal x = 0 -> u x = 0) ->
  forall x, normal x = 0 -> difference_quotient_dir u e t x = 0.
Proof.
move=> hu x hx; rewrite /difference_quotient_dir (hu x hx).
by rewrite hu ?giusti_8_4_tangential_translate // subrr scaler0.
Qed.

Definition giusti_10_3_tangential_test (zeta : X -> R) (u : X -> Y) t : X -> Y :=
  difference_quotient_dir (fun x => (zeta x)^+2 *: difference_quotient_dir u e t x) e (-t).

Theorem giusti_10_3_tangential_test_on_face zeta u t :
  (forall x, normal x = 0 -> u x = 0) ->
  forall x, normal x = 0 -> giusti_10_3_tangential_test zeta u t x = 0.
Proof.
move=> hu; apply: giusti_8_4_tangential_quotient_on_face=> x hx.
by rewrite (@giusti_8_4_tangential_quotient_on_face u t hu x hx) scaler0.
Qed.
End TangentialTest.
