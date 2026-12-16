(** Isakov (1987), Section 3, pp. 284–285. For the linear
    modulus, the approximate Lipschitz condition is a finite
    approximate upper bound on the Taylor remainder divided
    by the distance to the power r+1. It implies the order-r
    approximate Taylor condition used to select compact jets. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions MeasureRestriction MetricDensities MetricDensityZero
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic
  SymmetricMultiIndices SymmetricDividedMonomials.
From Isakov1987 Require Import ApproximateJet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ApproximateLipschitzJet.
Variables (R : realType) (n m r : nat).
Local Notation E := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Ymetric := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation LM := (@euclidean_lebesgue_is_measure R n).
Local Notation M := (symmetric_multi_index n).
Local Notation zero := (symmetric_multi_zero n).
Variables (A : set X) (f : M -> X -> Ymetric).
Local Notation error x y := (N m (f zero y-@isakov_1_taylor_polynomial R n m r f zero x y)).
Local Notation bad i x b := ((A `\` [set x]) `&` [set y : X | b < error x y/(N n (y-x))^+i]).

Definition isakov_1987_approximate_linear_remainder_jet :=
  (forall a, (symmetric_multi_degree a <= r)%N ->
    is_measure_measurable_function (measure_restrict L A) (partial_function_total (f a))) /\
  measure_almost_everywhere_on L A [set x : X |
    exists b : R, 0 < b /\ partial_function_graph (metric_density n (measure_restrict L (bad r.+1 x b))) x 0%E].

Lemma isakov_2_linear_remainder_order_reduction :
  isakov_1987_approximate_linear_remainder_jet -> @isakov_1_jet_approximately_differentiable R n m r A f.
Proof.
move=> [measured coefficients]; split; first exact: measured.
rewrite /measure_almost_everywhere_on in coefficients *.
apply: (measure_null_subset LM _ coefficients)=> x [Ax fails]; split; first exact: Ax.
move=> [c [c0 density_zero]]; apply: fails=> e e0.
apply: (@metric_restricted_density_zero_local_mono R X n L (bad r x e) (bad r.+1 x c) x LM _ density_zero).
exists (e/c); split; first exact: divr_gt0 e0 c0.
move=> y close [[Ay different] above]; split; first by split.
have distance : mdist x y = N n (y-x) by rewrite metric_sym inner_metric_distanceE.
have d0 : 0 < N n (y-x) by rewrite inner_norm_gt0 subr_eq0; exact/eqP.
have inc : c*N n (y-x) < e.
  by move: close; rewrite distance ltr_pdivlMr // mulrC.
have powers0 : 0 < (N n (y-x))^+r := exprn_gt0 r d0.
have high : e*(N n (y-x))^+r < error x y.
  by move: above; rewrite /mkset ltr_pdivlMr.
change (is_true (c < error x y/(N n (y-x))^+r.+1)).
rewrite ltr_pdivlMr ?exprn_gt0 // exprS mulrA.
have distance_bound : c*N n (y-x)*(N n (y-x))^+r < e*(N n (y-x))^+r by rewrite ltr_pM2r.
exact: (lt_trans distance_bound high).
Qed.

End ApproximateLipschitzJet.
