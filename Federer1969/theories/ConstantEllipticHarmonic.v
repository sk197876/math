(** Federer (1969), 5.2.5, p. 538. A smooth map is
    harmonic for a constant form if its differential
    satisfies the homogeneous weak equation. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness SymmetricForms NormRegularity CurrentMapDifferential
  EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [is_constant_elliptic_harmonic]: Federer 5.2.5, p. 538,
    definition of a map harmonic for the symmetric form
    on the space of linear maps. The weak equation uses the
    original test functions and Lebesgue integral. *)
Definition is_constant_elliptic_harmonic (R : realType) (m k : nat)
    (U : set (R_n R m)) (A : S_m (Hom (R_n R m) (R_n R k)) R^o 2)
    (f : R_n R m -> R_n R k) :=
  norm_class_all_orders (inner_norm_real_norm (@euclidean_inner_productP R m))
    (inner_norm_real_norm (@euclidean_inner_productP R k)) U f /\
  forall theta, is_elliptic_system_test U theta ->
    is_elliptic_energy U (fun _ => A)
      (@current_map_differential R m k U f)
      (@current_map_differential R m k U theta) 0.
