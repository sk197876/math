(** Federer (1969), 5.2.8(1), p. 544.  The connected boundary of a
    positive-radius ball admits only the radial orientation and its
    opposite, by the uniqueness clause of 4.1.31, p. 389. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CoveringFamilyUP EuclideanSubmanifoldUP CurrentCoefficientNorms
  GaussGreenOrientationUP GaussGreenOrientationSealed SubmanifoldOrientationConnected
  BallRadialOrientingField.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section BallOrientation.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variable j : nat.
Local Notation X := (R_n R j.+1).
Local Notation hip := (@euclidean_inner_productP R j.+1).
Local Notation N := (inner_norm hip).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hip)).
Variable r : R.
Local Notation A := ([set x : X | N x < r]).
Local Notation S := (@closure XT A `\` A).
Hypothesis hOpen : @open XT A.
Hypothesis hBound : @metric_set_bounded R XT A.
Hypothesis hNonempty : exists x, A x.
Hypothesis hConnected : @connected XT S.
Hypothesis hBoundary : @is_euclidean_submanifold R j.+1 j 1 S.
Local Notation zeta := (@GaussGreenOrientation.value R h2 j A hOpen hBound hNonempty hConnected hBoundary).
Local Notation radial := (@ball_radial_field R h2 j S r).

(** Source for [ball_radial_orientation_dichotomy]: apply the two-field
    conclusion of 4.1.31, p. 389, to its sealed boundary-current
    orientation and the radial tangent field on the same sphere. *)
Theorem ball_radial_orientation_dichotomy :
  (0 < j)%N -> 0 < r -> S = [set x | N x = r] ->
  zeta = radial \/ zeta = (fun b => -radial b).
Proof.
move=> hj hr hS.
apply: (@submanifold_orientations_at_most_two R h2 j.+1 j S radial zeta).
- exact: (@ball_radial_orienting_field R h2 j S r hj hr hS).
- exact: (@GaussGreenOrientation.laws R h2 j A hOpen hBound hNonempty hConnected hBoundary).1.
- exact: hConnected.
Qed.
End BallOrientation.
