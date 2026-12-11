(** Giusti (2003), section 3.3, equations (3.14)–(3.17).
    The length of the list of classical partials is the Hilbert
    length of the scalar differential used in the Sobolev estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm EllipticScalarGradient ScalarInnerProduct Hom HomInnerCoordinates
  EuclideanStiefelInnerSplitting.
From GT2001 Require Import SobolevClassicalGradient.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section SobolevClassicalGradientLength.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X R^o).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@elliptic_scalar_gradient_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation e := (@coordinate_basis R m).
Local Notation grad := (@gt_classical_gradient R m).

Lemma giusti_3_9_classical_gradient_length (D : X -> H) x :
  NX (grad D x) = NH (D x).
Proof.
symmetry; apply: inner_norm_value; first exact: inner_norm_nonnegative.
rewrite inner_norm_sqr /euclidean_inner_product /elliptic_scalar_gradient_product.
rewrite (@hom_inner_orthonormal_sum R X R^o _ _ hX (@scalar_inner_productP R)
  m e (@coordinate_basisP R m) m e (@coordinate_basisP R m)
  (@euclidean_coordinate_orthonormal_family R m)).
by apply: eq_bigr=> i _; rewrite /gt_classical_gradient !ffunE.
Qed.

Lemma giusti_3_9_classical_gradient_subtract (D F : X -> H) x :
  grad (fun y => D y-F y) x = grad D x - grad F x.
Proof.
apply/ffunP=> i.
by rewrite /gt_classical_gradient !ffunE.
Qed.

Lemma giusti_3_9_classical_gradient_cutoff (eta f : X -> R^o) (J D : X -> H) x :
  grad (fun y => eta y*:D y+f y*:J y) x =
    eta x*:grad D x + f x*:grad J x.
Proof.
apply/ffunP=> i.
by rewrite /gt_classical_gradient !ffunE !hom_addE !hom_scaleE.
Qed.
End SobolevClassicalGradientLength.
