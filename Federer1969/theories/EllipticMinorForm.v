(** Federer (1969), 5.2.3, p. 536: the term in the example
    of a strongly elliptic coefficient field with negative
    integrated energy is twice the chosen two-by-two minor
    of a gradient. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals ring.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm SymmetricForms
  EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section Minor.
Variable R : realType.
Variable V : lmodType R.
Variables a b c d : Hom V R^o.

(** Source for [elliptic_quadratic_minor]: the diagonal minor
    beta in Federer 5.2.3, p. 536. The four linear maps are
    the four entries of the selected two-by-two block. *)
Definition elliptic_quadratic_minor (v : V) : R := a v * d v - b v * c v.

(** Source for [elliptic_minor_polarization]: the symmetric
    coefficient expression on p. 536 of Federer 5.2.3. *)
Definition elliptic_minor_polarization (u v : V) : R :=
  a u * d v + d u * a v - b u * c v - c u * b v.

(** Source for [elliptic_minor_polarization_bilinear]: the
    mixed coefficient expression in the example of Federer 5.2.3,
    p. 536, is symmetric and bilinear. *)
Lemma elliptic_minor_polarization_bilinear :
  is_symmetric_bilinear elliptic_minor_polarization.
Proof.
have hEntry (L : Hom V R^o) (t : R) (x y : V) : L (t*:x+y)=t*L x+L y.
  by rewrite -!(hom_as_linearE L) linearP.
split; last by move=> u v; rewrite /elliptic_minor_polarization; ring.
split.
- move=> v t x y.
  change (elliptic_minor_polarization (t*:x+y) v =
    t * elliptic_minor_polarization x v + elliptic_minor_polarization y v).
  rewrite /elliptic_minor_polarization !hEntry; ring.
- move=> v t x y.
  change (elliptic_minor_polarization v (t*:x+y) =
    t * elliptic_minor_polarization v x + elliptic_minor_polarization v y).
  rewrite /elliptic_minor_polarization !hEntry; ring.
Qed.

End Minor.
