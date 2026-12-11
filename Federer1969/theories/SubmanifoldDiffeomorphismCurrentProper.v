(** Federer (1969), 4.1.31, p. 391:
    the original diffeomorphism is proper
    on every actual current support.
    Reuse the preceding inverse-map properness
    law; it needs neither global
    mass nor compact support. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormDiffeomorphismUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces
  CurrentProperSupport CurrentInvertibleMapProperSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_diffeomorphism_current_proper]:
    no properness premise is added
    to the original image identity
    of 4.1.31, p. 391.
    Relative closedness of actual support
    and continuity of the original
    inverse supply it. *)
Theorem submanifold_diffeomorphism_current_proper
    (R : realType) (h2 : (1+1:R)!=0) n m
    (U V : set (R_n R n))
    (hU : forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (f g : R_n R n -> R_n R n)
    (hD : is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U V f g 1%N)
    (T : @current_space R h2 n U hU m) :
  @is_current_proper_on_support R h2 n n m U hU V T f
    (@norm_diffeomorphism_maps R (R_n R n) (R_n R n)
      (inner_norm (@euclidean_inner_productP R n))
      (inner_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U V f g 1%N hD).
Proof.
exact: (@current_invertible_map_proper_on_support R h2 n n m U V hU T f g
  (norm_diffeomorphism_maps hD) (norm_diffeomorphism_inverse_maps hD)
  (norm_diffeomorphism_left_inverse hD) (norm_diffeomorphism_right_inverse hD)
  (norm_class_continuous (norm_diffeomorphism_inverse_class hD))).
Qed.
