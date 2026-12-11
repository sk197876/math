(** Federer (1969), 4.1.31, p. 391:
    R^m has the usual constant orientation
    e1 wedge ... wedge em. Reuse
    the constant-plane result and the earlier
    top exterior norm and associated-space laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import AssociatedSubspace FiniteExteriorPowers
  ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates LinearBasis ExteriorGrading SimpleElementary SimpleProducts
  ExteriorFrameUnitNorm CurrentCoefficientNorms SubmanifoldOrientationUP
  SubmanifoldConstantPlaneOrientation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section StandardOrientation.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation Full := (@setT X).
Local Notation a := (e_lambda (@coordinate_basis R m) (ord_tuple m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hVN := (@current_vector_mass_real_norm R h2 m m).

(** Source for [standard_euclidean_orientation_plane]: the
    usual top vector spans the whole
    associated space in the R^m example
    of 4.1.31, p. 391. The
    original associated-subspace laws include the
    empty basis when the source is R^0. *)
Lemma standard_euclidean_orientation_plane :
  [set v : X | FedererSimple.T a v] = Full.
Proof.
have hAll : forall v : X, FedererSimple.T a v.
  apply: (@basis_induction R [the choiceType of 'I_m] X
    (@coordinate_basis R m) (@coordinate_basisP R m)
    (fun v => FedererSimple.T a v)).
  - exact: subspace_zero.
  - move=> u v; exact: subspace_add.
  - move=> c v; exact: subspace_scale.
  - move=> i; exact: (@product_associated_generator R X m (@coordinate_basis R m) i).
apply/seteqP; split=> v hV; first exact: Logic.I.
exact: hAll v.
Qed.

(** Source for [standard_euclidean_orienting_field]: the
    standard orientation, 4.1.31, p. 391, second paragraph.
    Read R^m for R^n in the first line. The m standard basis
    vectors of R^m give a unit vector in its top exterior power. *)
Theorem standard_euclidean_orienting_field :
  @is_submanifold_orienting_field R h2 m m Full
    (fun _ : set_type (Full : set (real_norm_metric_space hNX)) =>
      (a : real_norm_metric_space hVN)).
Proof.
have hField := @simple_plane_constant_orienting_field R h2 m m a
  (@product_simple R X m (@coordinate_basis R m))
  (@euclidean_top_product_unit_norm R h2 m).
by rewrite standard_euclidean_orientation_plane in hField.
Qed.

(** Source for [standard_euclidean_orientable]: the
    usual orientation gives orientability in
    the printed positive-degree convention of
    4.1.31, pp. 389 and 391. *)
Theorem standard_euclidean_orientable :
  (0<m)%N -> @is_orientable_euclidean_submanifold R h2 m m Full.
Proof.
move=> hM.
have hOrientable := @simple_plane_orientable R h2 m m a hM
  (@product_simple R X m (@coordinate_basis R m))
  (@euclidean_top_product_unit_norm R h2 m).
by rewrite standard_euclidean_orientation_plane in hOrientable.
Qed.
End StandardOrientation.
