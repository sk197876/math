(** Giusti (2003), section 10.4, equation (10.61), p. 369.
    Identify the linear-map-valued weak gradient constructed from
    its scalar derivatives in the energy and norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates EuclideanCoordinateHom EuclideanHomInnerCharts
  InnerNorm HomInnerCoordinates EuclideanStiefelInnerSplitting ClassOneWeakHarmonic.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section DirichletGradientAssembly.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation N := (inner_norm (@euclidean_hom_inner_productP R m k)).

Definition giusti_10_61_assemble_gradient (u : 'I_m -> 'I_k -> R^o) : H :=
  @coordinate_hom R m Y (fun i => [ffun j => u i j]).

Lemma giusti_10_61_assembled_gradientE u i j :
  giusti_10_61_assemble_gradient u (e i) j = u i j.
Proof.
have hOne : e i i = 1 by rewrite /coordinate_basis ffunE eqxx.
have eR : (\sum_(l < m | l != i) (e i l)*:[ffun j => u l j]) = 0.
  apply: big1=> l hl.
  by rewrite /coordinate_basis ffunE (negbTE hl) scale0r.
rewrite /giusti_10_61_assemble_gradient coordinate_homE (bigD1 i) //=.
by rewrite hOne scale1r eR addr0 ffunE.
Qed.

Lemma giusti_10_61_gradient_difference_square (u : 'I_m -> 'I_k -> R^o) (L : H) :
  (N (L-giusti_10_61_assemble_gradient u))^+2 =
    \sum_(ij : 'I_m * 'I_k) (L (e ij.1) ij.2-u ij.1 ij.2)^+2.
Proof.
rewrite elliptic_hom_norm_square pair_bigA.
apply: eq_bigr=> -[i j] _ /=.
have eDiff : (L-giusti_10_61_assemble_gradient u) (e i) =
    L (e i)-giusti_10_61_assemble_gradient u (e i).
  have he : (L-giusti_10_61_assemble_gradient u) (e i)+giusti_10_61_assemble_gradient u (e i) = L (e i).
    by rewrite -hom_addE subrK.
  by move: (congr1 (fun z : Y => z-giusti_10_61_assemble_gradient u (e i)) he); rewrite addrK.
have eEntry : (L (e i)-giusti_10_61_assemble_gradient u (e i)) j = L (e i) j-u i j.
  rewrite !ffunE.
  change (L (e i) j-giusti_10_61_assemble_gradient u (e i) j = L (e i) j-u i j).
  by rewrite giusti_10_61_assembled_gradientE.
exact: (congr1 (fun z : R => z^+2) (eq_trans (congr1 (fun w : Y => w j) eDiff) eEntry)).
Qed.

Lemma giusti_10_61_gradient_pairing (u : 'I_m -> 'I_k -> R^o) (L : H) :
  dot (giusti_10_61_assemble_gradient u) L =
    \sum_(ij : 'I_m * 'I_k) u ij.1 ij.2*L (e ij.1) ij.2.
Proof.
rewrite /euclidean_hom_inner_product
  (@hom_inner_orthonormal_sum R X Y _ _
    (@euclidean_inner_productP R m) (@euclidean_inner_productP R k)
    m e (@coordinate_basisP R m) m e (@coordinate_basisP R m)
    (@euclidean_coordinate_orthonormal_family R m)).
rewrite /euclidean_inner_product pair_bigA.
apply: eq_bigr=> -[i j] _.
change (giusti_10_61_assemble_gradient u (e i) j*L (e i) j = u i j*L (e i) j).
by rewrite giusti_10_61_assembled_gradientE.
Qed.
End DirichletGradientAssembly.
