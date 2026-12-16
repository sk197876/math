(** Isakov (1987), Section 1, p. 280 of the English translation.
    A jet of order r consists of measurable coefficient functions
    indexed by the partial derivatives of orders at most r. The
    function of order zero has the approximate Taylor expansion
    specified by the entire jet. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions MeasureRestriction MetricDensities MeasureAlmostUP
  MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic
  SymmetricMultiIndices SymmetricDividedMonomials.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateJet.
Variables (R : realType) (n m r : nat).
Local Notation E := (R_n R n).
Local Notation F := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation M := (symmetric_multi_index n).
Local Notation deg := (@symmetric_multi_degree n).
Local Notation indices := {ffun 'I_n -> 'I_r.+1}.
Local Notation zero_index := ([ffun _ : 'I_n => 0%N]).

Definition isakov_1_multi_index (b : indices) : M := [ffun i => val (b i)].

Definition isakov_1_shift_index (a b : M) : M := [ffun i => (a i + b i)%N].

Definition isakov_1_taylor_polynomial (f : M -> E -> F) (a : M) (x y : E) : F :=
  \sum_(b : indices | (deg a + deg (isakov_1_multi_index b) <= r)%N)
    ((\prod_i (y-x) i ^+ (val (b i))) / (symmetric_multi_factorial (isakov_1_multi_index b))%:R)
      *: f (isakov_1_shift_index a (isakov_1_multi_index b)) x.

Definition isakov_1_jet_approximately_differentiable (A : set X) (f : M -> X -> Y) :=
  (forall a, (deg a <= r)%N ->
    is_measure_measurable_function (measure_restrict L A) (partial_function_total (f a))) /\
  measure_almost_everywhere_on L A [set x : X |
    forall eps : R, 0 < eps ->
    partial_function_graph (metric_density n (measure_restrict L
      ((A `\` [set x]) `&` [set y : X | eps < N m
        (f zero_index y-isakov_1_taylor_polynomial f zero_index x y) / (N n (y-x))^+r]))) x 0%E].

End ApproximateJet.
