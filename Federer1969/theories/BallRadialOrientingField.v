(** Federer (1969), 5.2.8(1), p. 544.  The radial field on the
    boundary sphere satisfies the intrinsic orienting-field conditions
    of 4.1.31, p. 389.  All topologies and tangent cones are those of
    the original currents. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormFiniteLinearBound
  NormBoundedLinearTopology InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  ExteriorGrading ExteriorNorm AssociatedSubspace CurrentCoefficientNorms
  TangentConeUP SubmanifoldOrientationUP IsotropyGroupTopology
  BallSphereTangent BallRadialOrientationAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section RadialField.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variable j : nat.
Local Notation X := (R_n R j.+1).
Local Notation hip := (@euclidean_inner_productP R j.+1).
Local Notation N := (inner_norm hip).
Local Notation hN := (inner_norm_real_norm hip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation V := (exterior_power X j).
Local Notation M := (@current_vector_mass R h2 j.+1 j).
Local Notation hM := (@current_vector_mass_real_norm R h2 j.+1 j).
Local Notation VT := (real_norm_metric_space hM).
Variable S : set X.
Variable r : R.
Local Notation BT := [the topologicalType of set_type (S : set XT)].

(** Source for [ball_radial_field]: the radial choice for the sphere
    boundary element in 5.2.8(1), p. 544, evaluated on the original
    boundary subtype from 4.1.31, p. 391. *)
Definition ball_radial_field (b : BT) : VT :=
  ball_radial_orientation h2 (r^-1 *: set_val b).

(** Source for [ball_radial_orienting_field]: 4.1.31, p. 389,
    applied to the positive-dimensional spheres of 5.2.8(1), p. 544. *)
Theorem ball_radial_orienting_field :
  (0 < j)%N -> 0 < r -> S = [set x | N x = r] ->
  @is_submanifold_orienting_field R h2 j.+1 j S ball_radial_field.
Proof.
move=> hj hr hS.
have hPoint (b : BT) : N (set_val b) = r.
  have hb : S (set_val b) := set_valP b.
  by move: hb; rewrite {1}hS.
have hL : linear (fun x : X => ball_radial_orientation h2 (r^-1 *: x)).
  move=> c x y; rewrite scalerDr !scalerA [r^-1*c]mulrC -scalerA.
  exact: ball_radial_orientation_linear.
pose L : Hom X V := @HomMap R X V _ (introT (asboolP _) hL).
have hBound := @norm_finite_linear_bounded R X V N M hN hM j.+1
  (@coordinate_basis R j.+1) (@coordinate_basisP R j.+1) L.
have hCont := @norm_bounded_linear_continuous R X V N M hN hM L hBound.
constructor.
- move=> b; exact (@continuous_comp BT XT VT set_val L b
    (@set_type_val_continuous XT S b) (hCont (set_val b))).
- move=> b; apply: ball_radial_orientation_simple hj _.
  exact: ball_sphere_unit_normal hr (hPoint b).
- move=> b; rewrite /ball_radial_field ball_radial_orientation_norm.
  exact: ball_sphere_unit_normal hr (hPoint b).
- move=> b; rewrite {1}hS (ball_sphere_tangent_hyperplane hr (hPoint b)).
  apply/seteqP; split=> v hv.
  + exact: (ball_radial_orientation_plane h2 _ _).2 hv.
  + exact: (ball_radial_orientation_plane h2 _ _).1 hv.
Qed.
End RadialField.
