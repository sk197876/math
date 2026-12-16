(** Allard and Almgren (1976), Section 3, pp. 88–90. The open
    interval of the affine line between its two boundary points. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Definition allard_almgren_3_open_segment (R : realType) (n : nat)
    (x y : inner_metric_space (@euclidean_inner_productP R n)) :
    set (inner_metric_space (@euclidean_inner_productP R n)) :=
  [set (x+t*:(y-x))%R | t in [set t : R | (0 < t < 1)%R]].
