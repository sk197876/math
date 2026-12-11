(** Federer (1969), 4.1.31, pp. 390–391:
    a simple unit m-vector orients its
    associated linear plane by the constant
    field. This agrees with 1.6.2,
    p. 24. Reuse the proved linear-plane
    submanifold and closed-subspace tangent laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import FiniteCoordinates
  ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  InnerNorm HilbertFormCompactness GrassmannSubspaces GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLinearMaps ExteriorGrading ExteriorNorm
  AssociatedSubspace NonzeroSimple CurrentCoefficientNorms
  TangentConeUP TangentClosedSubspace FiniteNormSubspaceClosed
  EuclideanSubmanifoldUP LinearPlaneSubmanifold SubmanifoldOrientationUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section ConstantPlaneOrientation.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Variable a : V.
Local Notation B := [set v : X | FedererSimple.T a v].
Local Notation BT := [the topologicalType of set_type (B : set XT)].

(** Source for [simple_plane_constant_orienting_field]:
    the paragraph starting on p. 390
    and ending on p. 391 in
    4.1.31. The constant field has
    exactly the associated plane as its
    tangent at every original plane point. *)
Theorem simple_plane_constant_orienting_field :
  simple a -> EN a = 1 ->
  @is_submanifold_orienting_field R h2 n m B (fun _ : BT => (a : VT)).
Proof.
move=> hSimple hUnit.
have hNonzero : a != 0.
  by rewrite -(exterior_norm_eq0 h2 (@euclidean_inner_productP R n))
    hUnit oner_eq0.
pose z := nonzero_simple_lift hNonzero hSimple.
pose Z := @associated_G R X m h2 z.
have hClosed : @closed XT (grassmann_val Z : set X).
  exact: (@finite_norm_subspace_closed R X NX hNX n
    (@coordinate_basis R n) (@coordinate_basisP R n)
    (grassmann_val Z) m (grassmann_proof Z)).
constructor.
- exact: (@cst_continuous BT VT a).
- by move=> b.
- by move=> b.
- move=> b.
  have hMember : grassmann_val Z (set_val b) := set_valP b.
  exact: (@norm_tangent_closed_subspace R X NX hNX (grassmann_val Z)
    (set_val b) hClosed hMember).
Qed.

(** Source for [simple_plane_orientable]:
    the same constant-plane paragraph of
    4.1.31, pp. 390–391, with the
    printed positive-degree orientability convention.
    The submanifold assertion comes from
    the existing identity-chart proof. *)
Theorem simple_plane_orientable :
  (0<m)%N -> simple a -> EN a = 1 ->
  @is_orientable_euclidean_submanifold R h2 n m B.
Proof.
move=> hM hSimple hUnit; split; first exact hM.
have hNonzero : a != 0.
  by rewrite -(exterior_norm_eq0 h2 (@euclidean_inner_productP R n))
    hUnit oner_eq0.
pose z := nonzero_simple_lift hNonzero hSimple.
pose Z := @associated_G R X m h2 z.
split.
- exact: (@linear_plane_submanifold R n m 1 Z).
- exists (fun _ : BT => (a : VT)).
  exact: simple_plane_constant_orienting_field hSimple hUnit.
Qed.
End ConstantPlaneOrientation.
