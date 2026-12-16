(** Santilli (2019), Definition 2.3, p. 1019. The exceptional
    sets are the superlevel sets of the Taylor error quotients.
    The point of differentiation is omitted from the quotients. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanLebesgueDimensions MeasureRestriction MetricDensities PartialFunctionUP
  PolynomialFunctions PolynomialRepresentations RealPower.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateFunctionDifferentiability.
Variables (R : realType) (m l : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation E := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R m).

Definition santilli_2_3_density_zero (A : set X) (a : X) : Prop :=
  partial_function_graph (metric_density m (measure_restrict L A)) a 0%E.

Definition santilli_2_3_polynomial_candidate (A : set X) (f : E -> Y) (a : X)
    (k : nat) (alpha : R) (P : PolynomialFunction E Y) : Prop :=
  (polynomial_degree P <= k)%N /\ (A a -> P a = f a) /\
  (alpha = 0 -> forall eps, 0 < eps -> santilli_2_3_density_zero
    ((A `\` [set a]) `&` [set x : X | eps < N l (f x-P x)/(N m (x-a))^+k]) a) /\
  (0 < alpha -> exists c : R, santilli_2_3_density_zero
    ((A `\` [set a]) `&` [set x : X | c < N l (f x-P x)/real_power (N m (x-a)) (k%:R+alpha)]) a).

Definition santilli_2_3_approximately_differentiable (A : set X) (f : E -> Y)
    (a : X) (k : nat) (alpha : R) : Prop :=
  (0 < m)%N /\ (0 < l)%N /\ 0 <= alpha <= 1 /\
  santilli_2_3_density_zero (~` A) a /\
  exists P, santilli_2_3_polynomial_candidate A f a k alpha P.

End ApproximateFunctionDifferentiability.
