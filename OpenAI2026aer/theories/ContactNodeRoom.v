(** OpenAI (2026), proof of Proposition 4.3.
    Room at every scale of a large node. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar ContactRoom ContactParameters ContactWeight.
From Federer Require Import NormMetricScaleContinuity EuclideanCoordinateMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section NodeRoom.
Variable R : realType.
Local Notation pow := (@real_power R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation rho N T r := (r/pow T (4*N)).

(** Source for [aer_contact_margin]: blueprint eq:ct:recursion-parameters.
    The weight of the subtracted background lies in the
    range required by Lemma 4.2. *)
Lemma aer_contact_margin (N T : R) :
    0 <= N -> 1 <= T -> 0 < pow T (-N) <= 1 /\
      pow T (-N) = (pow T N)^-1.
Proof.
move=> np t1.
have tp := lt_le_trans ltr01 t1.
split.
- apply/andP; split; first exact (real_power_strictly_positive _ tp).
  rewrite -[leRHS](@real_power_zero_exponent R T).
  by apply: (aer_contact_power_le t1); lra.
by rewrite !(real_power_positive_base _ tp) mulNr real_exponential_negative_inverse.
Qed.

(** Source for [aer_contact_scaled_localisation]: blueprint
    eq:ct:stopping-q. This compares the upper scale directly
    with the range of the weight estimate in Lemma 4.2. *)
Lemma aer_contact_scaled_localisation (N T r c : R) :
    2 <= N -> 1 <= T -> 0 < r -> 0 < c -> c^-1 <= T ->
    rho N T r <= c*(pow T (-N))^+2*r/T^+2.
Proof.
move=> high t1 rp cp small.
have np : 0 <= N by lra.
have le := @aer_contact_localisation_ratio R N T r c high t1 rp cp small.
rewrite ler_pdivrMr // in le.
by rewrite (@aer_contact_margin N T np t1).2 exprVn mulrAC.
Qed.

Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation room := (@aer_contact_room R n).

(** Source for [aer_contact_node_room]: blueprint eq:ct:bad-total.
    Any contact in the closed support ball of the weight
    has the required room for the charging argument. *)
Theorem aer_contact_node_room (l N T r s : R) (c x : X) :
    1 <= N -> 4 <= T -> 0 <= r -> 0 <= s -> s <= rho N T r ->
    room l c (4*r) -> mdist c x <= r -> room l x (L T*s).
Proof.
move=> n1 t4 rp sp sr space near.
have gain := @aer_contact_scale_room R N T r s n1 t4 rp sp sr.
apply: (@aer_contact_room_subset R n l c x _ _ space); by lra.
Qed.
End NodeRoom.
