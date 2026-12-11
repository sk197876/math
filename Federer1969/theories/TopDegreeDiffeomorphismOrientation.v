(** Federer (1969), 4.1.31, p. 391:
    the same global C1 coordinate change
    transports the standard orientation on every
    source subset with one global sign.
    Use the original all-point differential law;
    connectedness of the subset is unnecessary. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  functions classical_sets reals topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading FiniteCoordinates FiniteExteriorPowers CurrentCoefficientNorms
  SubmanifoldDiffeomorphismOrientationUP TopDegreeDiffeomorphismSignUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [top_degree_diffeomorphism_image_field_sign]:
    the image orientation of 4.1.31,
    p. 391, agrees at every actual
    image point with the global two-sign
    orientation. Empty and disconnected source
    subsets remain included. *)
Theorem top_degree_diffeomorphism_image_field_sign
    (R : realType) (h2 : (1+1:R)!=0) n
    (f : R_n R n->R_n R n) (A : set (R_n R n)) (s : R)
    (chi : set_type ((f @` A) : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n n)) :
  @is_top_degree_diffeomorphism_sign R h2 n f s ->
  @is_submanifold_diffeomorphism_orientation R h2 n n (fun _=>True) A f
    (fun _=>e_lambda (@coordinate_basis R n) (ord_tuple n)) chi ->
  chi=(fun _=>s*:e_lambda (@coordinate_basis R n) (ord_tuple n)).
Proof.
move=> hSign hChi; apply: funext=> c.
have [x hx hImage] := set_valP c.
pose b : set_type (A : set (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n)))) :=
  exist _ x (mem_set hx).
have hValue := @submanifold_diffeomorphism_orientation_value R h2 n n
  (fun _=>True) A f (fun _=>e_lambda (@coordinate_basis R n) (ord_tuple n))
  chi hChi b c hImage.
exact: eq_trans hValue (hSign.2 x).
Qed.
