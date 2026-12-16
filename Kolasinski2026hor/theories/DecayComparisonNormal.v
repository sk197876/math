(** MK2, Lemma 9.13, eq:dc:minimal.
    A normal vector to the comparison graph is zero if its
    component in the target of the graph is zero. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm AdjointUP TangentConeUP.
From Allard Require Import AllardFiniteMeanCurvature.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonNormal.
Variables (R : realType) (n k l : nat).
Local Notation E d := (R_n R d).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation hP d := (@euclidean_inner_productP R d).
Local Notation N d := (inner_norm (hP d)).
Variables (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Variables (j : Hom (E k) (E n)) (i : Hom (E l) (E n)).
Variables (M : set (E n)) (a : E n) (D : Hom (E k) (E l)).

Theorem mk2_9_13_comparison_normal_zero h :
  is_adjoint (P l) (P n) (hom_as_linear i) (hom_as_linear q) ->
  (forall z, z = j (p z)+i (q z)) ->
  (forall y, norm_tangent_cone (N n) M a (j y+i (D y))) ->
  @allard_is_finite_mean_curvature R n k M a h -> q h = 0 ->
  h = 0.
Proof.
move=> adjoint split_coordinates graph_tangent [normal _] vertical_zero.
have horizontal : h = j (p h).
  by move: (split_coordinates h); rewrite vertical_zero (lin0 (hom_linear i)) addr0.
have orthogonal := normal _ (graph_tangent (p h)).
rewrite (bilDl (inner_bilinear (hP n))) -horizontal in orthogonal.
have vertical : P n (i (D (p h))) h = 0.
  change (P n (hom_as_linear i (D (p h))) h = 0).
  rewrite -adjoint; change (P l (D (p h)) (q h) = 0).
  by rewrite vertical_zero (bil0r (inner_bilinear (hP l))).
rewrite vertical addr0 in orthogonal.
by apply/eqP; rewrite -(inner_self_eq0 (hP n)) orthogonal.
Qed.

End DecayComparisonNormal.
