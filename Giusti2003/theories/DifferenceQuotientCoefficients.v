(** Giusti (2003), Proposition 10.1, pp. 350–351, and Theorem 10.3,
    p. 352. The coefficient-difference identity in the test with
    the backward difference of the squared cut-off times the forward
    difference of the solution. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
From Federer Require Import Hom Bilinear SymmetricForms EllipticSystemForms
  EllipticSymbolOperator DifferenceQuotientBasics.
Import GRing.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section QuotientCoefficients.
Variables (R : realType) (X Y : lmodType R).
Local Notation H := (Hom X Y).
Variable A : X -> S_m H R^o 2.
Variable G : X -> H.

Theorem giusti_10_1_difference_coefficient_pair x e t Q :
  t^-1 * (elliptic_form_value (A (x+t*:e)) (G (x+t*:e)) Q -
          elliptic_form_value (A x) (G x) Q) =
  elliptic_form_value (A (x+t*:e)) (difference_quotient_dir G e t x) Q +
  elliptic_form_value (difference_quotient_dir A e t x) (G x) Q.
Proof.
pose y := x+t*:e.
have [h _] := elliptic_form_symmetric_bilinear (A y).
rewrite /difference_quotient_dir -/y (bilZl h).
have eG : elliptic_form_value (A y) (G y-G x) Q =
    elliptic_form_value (A y) (G y) Q - elliptic_form_value (A y) (G x) Q.
  rewrite (bilDl h) -[(- G x)]scaleN1r (bilZl h) !scalar_scaleE mulN1r.
  by [].
rewrite eG /elliptic_form_value sform_scaleE sform_addE -[(- A x)]scaleN1r
  sform_scaleE !scalar_scaleE mulN1r.
ring.
Qed.
End QuotientCoefficients.
