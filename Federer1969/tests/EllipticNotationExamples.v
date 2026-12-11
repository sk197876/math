(** Boundary cases for the integral and Hölder notation in
    Federer (1969), 5.2.1, p. 532. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import EuclideanInnerProduct InnerProductUP InnerMetric
  EuclideanLebesgueDimensions EuclideanBallVolume PartialFunctionUP PartialFunctionBasic
  MeasureIntegralUP MeasurableFunctionUP ExtendedRealOrderTopology ExtendedPositivePower
  EllipticL2 EllipticL2Diagonal EllipticL2SquaredIntegral HolderConstant
  EllipticBallAveragingFubini EllipticEuclideanBallAverage EllipticBallL2Average
  EllipticSymmetricDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [elliptic_holder_empty_domain]: the least
    nonnegative bound in Federer 5.2.1, p. 532, equals zero
    when there are no pairs of points to test. *)
Example elliptic_holder_empty_domain (R : realType) (X Y : metricType R)
    (f : X -> Y) (delta : R) :
  holder_constant set0 f delta = 0.
Proof.
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: (@holder_constant_least_finite R X Y set0 f delta 0%R).
  split; first exact: lexx.
  by move=> x y [].
- exact: holder_constant_nonnegative.
Qed.

(** Source for [elliptic_ball_average_zero_dimension]: the
    ball-averaging formula in Federer 5.2.1, p. 532, has
    multiplier one in the limiting dimension zero, as in
    `alpha(0)=1` of 2.7.16, p. 135. *)
Example elliptic_ball_average_zero_dimension (R : realType)
    (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B)
    (f : partial_function (inner_metric_space (@euclidean_inner_productP R 0%N))
      (inner_metric_space hB)) (r : R) :
  (0 < r)%R ->
  is_measure_measurable_function (@euclidean_lebesgue_measure R 0%N) f ->
  is_measure_integral (@euclidean_lebesgue_measure R 0%N)
    (partial_function_total (fun b => extended_positive_power
      (elliptic_ball_l2_norm b r f) 2%R : extended_real_line R))
    (extended_positive_power (elliptic_l2_norm
       (@euclidean_lebesgue_measure R 0%N) f) 2%R).
Proof.
move=> hr hf.
have h := @elliptic_partial_ball_l2_average R 0%N V B hB f r hr hf.
by rewrite euclidean_unit_ball_volume0 expr0 mulr1 mul1e in h.
Qed.
