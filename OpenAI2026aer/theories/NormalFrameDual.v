(** OpenAI (2026), Lemma 2.10. Differentiating the normal coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormClassOneLinearPostcompose NormBoundedLinearTopology
  InnerNorm InnerCauchy GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws FiniteCoordinates EuclideanHomOperator
  EuclideanRectangularAdjoint CoareaAdjointBound EuclideanGramDifferentialAlgebra
  AdjointLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NormalFrameDual.
Variables (R : realType) (j n : nat).
Local Notation V := (R_n R n).
Local Notation Z0 := (R_n R j).
Local Notation hZ := (@euclidean_inner_productP R j).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NZ := (inner_norm hZ).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ZH := (Hom V Z0).
Local Notation ZN := (@euclidean_operator_norm R n j).
Local Notation ZG := (@euclidean_operator_norm_is_norm R n j).
Local Notation ZV := (Hom Z0 V).
Local Notation oz := (@euclidean_operator_norm R j n).
Local Notation adj := (@euclidean_rectangular_adjoint R j n).

(** Source for [aer_normal_transpose]: blueprint eq:st:gauge.
    The adjoint of the normal frame gives the normal coordinates. *)
Definition aer_normal_transpose : Hom ZV ZH :=
  hom_of_linear (GRing.Linear.clone _ _ _ _ adj _).

(** Source for [aer_normal_transposeE]: blueprint eq:st:gauge. *)
Lemma aer_normal_transposeE (A : ZV) : aer_normal_transpose A = adj A.
Proof. by rewrite /aer_normal_transpose hom_of_linearE. Qed.

(** Source for [aer_normal_dual_field]: blueprint eq:st:frame-class.
    The adjoint is a bounded linear map between the spaces of
    rectangular operators, both with the operator norm. *)
Lemma aer_normal_dual_field (W : set V) (I0 : V -> ZV) (DI0 : V -> Hom V ZV) :
  is_norm_class_one_field N oz W I0 DI0 ->
  is_norm_class_one_field N ZN W (fun x => adj (I0 x))
    (fun x => hom_comp aer_normal_transpose (DI0 x)).
Proof.
move=> di.
have bounded : norm_bounded_linear oz ZN aer_normal_transpose.
  exists 1; split; first exact: ler01.
  move=> A; rewrite mul1r aer_normal_transposeE.
  exact (euclidean_adjoint_operator_bound A).
exact (@norm_class_one_linear_postcompose R V ZV ZH N oz ZN GN ZG
  W I0 DI0 aer_normal_transpose di bounded).
Qed.

(** Source for [aer_normal_dual_connection]: blueprint eq:st:gauge-bound.
    On a normal vector the derivative of the coordinate map
    acts by the adjoint of the connection matrix. *)
Lemma aer_normal_dual_connection (A D : ZV) (c : R) :
  0 <= c -> (forall v, NZ (adj A (D v)) <= c*NZ v) ->
  forall w, NZ (adj D (A w)) <= c*NZ w.
Proof.
move=> cn bound w.
have same : adj D (A w) = euclidean_rectangular_adjoint (hom_comp (adj A) D) w.
  apply: (inner_vectors_ext hZ)=> u.
  by rewrite !euclidean_rectangular_adjoint_pairing hom_compE (inner_symmetric hZ)
    euclidean_rectangular_adjoint_pairing (inner_symmetric hB).
rewrite same.
exact (@euclidean_rectangular_adjoint_bound R j j (hom_comp (adj A) D) c cn bound w).
Qed.
End NormalFrameDual.
