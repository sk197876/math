(** Menne (2010), 2.2, p. 374. Use the increment v from the
    point of approximation and write each affine component as
    its value there plus the action of its linear part on v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm EuclideanLebesgueDimensions CenteredBallRelations
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  MeasureApproximateLimitUP RealMetricBackground.
From Menne2010 Require Import MultiplePoints MatchingMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AffineMultiplePoints.
Variables (R : realType) (n m Q : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R m)].
Local Notation M := (menne_multiple_point_space Y Q).
Local Notation L := (Hom (R_n R n) (R_n R m)).

Definition menne_affine_multiple_point
    (values : 'I_Q -> R_n R m) (linear : 'I_Q -> L) (v : R_n R n) : M :=
  menne_qpoint_of_tuple [tuple (values i + linear i v : Y) | i < Q].

Definition menne_equal_base_linear_parts
    (values : 'I_Q -> R_n R m) (linear : 'I_Q -> L) :=
  forall i j, values i = values j -> linear i = linear j.

Definition menne_affine_remainder_quotient
    (D : set X) (f : X -> M) (a : X) (g : X -> M) :
    partial_function X (real_line_metric R) :=
  partial_function_source_restrict [set x | D x /\ x != a]
    (partial_function_total (fun x =>
      menne_matching_distance (f x) (g (x-a)) /
        inner_norm (@euclidean_inner_productP R n) (x-a))).

Definition menne_approximate_affine_model
    (D : set X) (f : X -> M) (a : X) (g : X -> M) :=
  D a /\ is_measure_approximate_limit (@euclidean_lebesgue_measure R n)
    (@centered_closed_ball_relation R [the metricType R of X])
    (menne_affine_remainder_quotient D f a g) a (0 : real_line_metric R).

End AffineMultiplePoints.
