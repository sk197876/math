(** Federer (1969), 4.1.31, p. 391:
    the original normalized exterior image
    fixes every value of the
    image orientation. This supporting
    uniqueness permits opaque selection without
    exposing a chart or inverse witness. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms
  SubmanifoldDiffeomorphismOrientationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_diffeomorphism_orientation_unique]:
    the field chi in 4.1.31,
    p. 391, has exactly its
    original values on the actual
    image, including empty B. *)
Theorem submanifold_diffeomorphism_orientation_unique
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U B : set (R_n R n)) (f : R_n R n -> R_n R n)
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (chi eta : set_type ((f @` B) : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)) :
  @is_submanifold_diffeomorphism_orientation R h2 n m U B f zeta chi ->
  @is_submanifold_diffeomorphism_orientation R h2 n m U B f zeta eta ->
  chi=eta.
Proof.
move=> hChi hEta; apply: funext=> c.
have [x hx hXC] := set_valP c.
pose b : set_type (B : set (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n)))) := exist _ x (mem_set hx).
have hValueChi := submanifold_diffeomorphism_orientation_value hChi (b:=b) (c:=c) hXC.
have hValueEta := submanifold_diffeomorphism_orientation_value hEta (b:=b) (c:=c) hXC.
exact: (eq_trans hValueChi (esym hValueEta)).
Qed.
