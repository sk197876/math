(** Kolasiński, Lemma 10.5, equation (diff-L2).
    The L^2 norm of the gradient in the interior estimate is
    the L^2 norm of its Hilbert length in the comparison estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import InnerProductUP InnerMetric InnerNorm InnerNormInequalities
  EllipticL2 PartialFunctionUP PartialFunctionBasic PartialNormPower
  MeasureUP MeasurableFunctionUP MeasureIntegralGraphEquivalence TotalScalarLpUP
  TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP FiniteLpLowerLimitFiniteness ExtendedPositivePower MeasureIntegralUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma mk2_10_5_elliptic_l2_norm_of_length (R : realType) (T : choiceType) (V : lmodType R)
    (Q : V -> V -> R) (hQ : is_inner_product Q) (mu : set T -> \bar R) (f : T -> V) :
  let F := partial_function_total (fun x => (f x : inner_metric_space hQ)) in
  let L := fun x => inner_norm hQ (f x) in
  is_measure mu -> is_measure_measurable_function mu F -> total_scalar_lp mu (2:R)%:E L ->
  elliptic_l2_norm mu F = (finite_total_scalar_lp_norm mu (2:R)%:E L)%:E.
Proof.
move=> F L measure_mu seen integrable.
pose n := finite_total_scalar_lp_norm mu (2:R)%:E L.
have n0 : 0 <= n.
  apply: (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws measure_mu (2:R)%:E)).
  exact integrable.
have length_integral := @nonnegative_total_lp_power_integral R T mu measure_mu 2 L integrable
  (fun x => inner_norm_nonnegative hQ (f x)).
have vector_integral : is_measure_integral mu (partial_norm_power (inner_norm hQ) 2 F)
    (extended_positive_power n%:E 2).
  apply: (measure_integral_graph_equivalent _ length_integral)=> x z.
  split.
  - move=> hz; exists (f x); split; first by [].
    exact hz.
  - move=> [y [hy hz]]; change (f x=y) in hy.
    by move: hz; rewrite -hy.
rewrite (@elliptic_l2_norm_of_integral R T mu V Q hQ F _ measure_mu seen vector_integral).
by rewrite extended_positive_power_root_cancel ?lee_fin ?ltr0n.
Qed.
