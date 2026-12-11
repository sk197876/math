(** Giusti (2003), section 8.5 and (10.63). Rotate a spherical
    boundary patch while keeping the same scalar Laplace form. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions reals ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerNorm InnerProductUP Bilinear Hom HomCompositionDeterminant
  EllipticSystemForms SymmetricForms OrthogonalMaps.
From Giusti2003 Require Import BoundaryFlatteningForms BoundaryOrthogonalForm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section BoundaryOrthogonalLaplaceForm.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation dotX := (@euclidean_inner_product R m).
Variable Q : Hom X X.
Hypothesis hQ : is_orthogonal_map dotX dotX (hom_as_linear Q).
Local Notation act P := (hom_comp P Q).

Lemma giusti_10_63_orthogonal_laplace_pairing (P Z : H) : dot (act P) (act Z) = dot P Z.
Proof.
have eAdd : act (P+Z)=act P+act Z by apply: hom_ext=> x; rewrite !hom_compE !hom_addE.
have hSum U V : (NH (U+V))^+2 = (NH U)^+2+2*dot U V+(NH V)^+2.
  rewrite !inner_norm_sqr (bilDl (inner_bilinear hH)) !(bilDr (inner_bilinear hH)).
  rewrite (inner_symmetric hH V U); ring.
have hNorm U := @giusti_10_3_orthogonal_gradient_norm R m k Q hQ U.
have e := hNorm (P+Z).
rewrite eAdd in e.
have e2 := congr1 (fun s : R => s^+2) e.
rewrite !hSum !hNorm in e2.
lra.
Qed.

Theorem giusti_10_63_orthogonal_laplace_form (A : S_m H R^o 2) :
  (forall P Z, elliptic_form_value A P Z=dot P Z) ->
  forall P Z, elliptic_form_value (@giusti_8_5_transformed_form R m k A Q 1) P Z=elliptic_form_value A P Z.
Proof.
move=> hA P Z.
rewrite giusti_8_5_transformed_formE mul1r !hA.
exact: giusti_10_63_orthogonal_laplace_pairing.
Qed.
End BoundaryOrthogonalLaplaceForm.
