(** Isakov (1987), Section 3 and Theorem 2, pp. 284–285.
    Specialise the modulus to t^alpha. The approximate upper
    bound for the Hölder Taylor quotient implies the integer
    approximate Taylor condition of Theorem 1. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions MeasureRestriction MetricDensities MetricDensityZero
  MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic
  SymmetricMultiIndices RealPower RealPowerContinuity.
From Isakov1987 Require Import ApproximateJet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolderApproximateJet.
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
Variables (A : set X) (f : M -> X -> Ymetric) (alpha : R).
Local Notation error x y := (N m (f zero y-@isakov_1_taylor_polynomial R n m r f zero x y)).
Local Notation dist x y := (N n (y-x)).
Local Notation bad x b := ((A `\` [set x]) `&`
  [set y : X | b*((dist x y)^+r*real_power (dist x y) alpha) < error x y]).

Definition isakov_1987_approximate_holder_remainder_jet :=
  (forall a, (symmetric_multi_degree a <= r)%N ->
    is_measure_measurable_function (measure_restrict L A) (partial_function_total (f a))) /\
  measure_almost_everywhere_on L A [set x : X |
    exists b : R, 0 < b /\
      partial_function_graph (metric_density n (measure_restrict L (bad x b))) x 0%E].

Lemma isakov_2_holder_remainder_order_reduction :
  0 < alpha -> isakov_1987_approximate_holder_remainder_jet ->
  @isakov_1_jet_approximately_differentiable R n m r A f.
Proof.
move=> alpha0 [measured coefficients]; split; first exact measured.
apply: (measure_null_subset LM _ coefficients)=> x [Ax fails]; split; first exact Ax.
move=> [c [c0 density_zero]]; apply: fails=> e e0.
pose exceptional := ((A `\` [set x]) `&` [set y : X | e < error x y/(dist x y)^+r]).
apply: (@metric_restricted_density_zero_local_mono R X n L exceptional (bad x c) x LM _ density_zero).
have e_c : 0 < e/c := divr_gt0 e0 c0.
have [delta delta0 local] := @real_power_local_bound R 0 alpha (e/c) (lexx 0) alpha0 e_c.
exists delta; split; first exact delta0.
move=> y close [[Ay different] above]; split; first by split.
have nonnegative := inner_norm_nonnegative (@euclidean_inner_productP R n) (y-x).
have near : `|0-dist x y| < delta.
  rewrite sub0r normrN (ger0_norm nonnegative).
  by move: close; rewrite metric_sym inner_metric_distanceE.
have small := local (dist x y) nonnegative near.
rewrite real_power_zero_base ?gt_eqF // sub0r normrN (ger0_norm (real_power_nonnegative _ _)) in small.
have compare : c*real_power (dist x y) alpha < e.
  have scaled_small : c*real_power (dist x y) alpha < c*(e/c) by rewrite ltr_pM2l.
  by move: scaled_small; rewrite mulrCA mulfV ?gt_eqF ?mulr1.
have d0 : 0 < dist x y by rewrite inner_norm_gt0 subr_eq0; exact/eqP.
have large : e*(dist x y)^+r < error x y by move: above; rewrite /mkset ltr_pdivlMr ?exprn_gt0.
have product : c*((dist x y)^+r*real_power (dist x y) alpha) =
    (c*real_power (dist x y) alpha)*(dist x y)^+r.
  by ring.
have scaled : (c*real_power (dist x y) alpha)*(dist x y)^+r < e*(dist x y)^+r.
  by rewrite ltr_pM2r ?exprn_gt0.
by rewrite /mkset product; exact: lt_trans scaled large.
Qed.

End HolderApproximateJet.
