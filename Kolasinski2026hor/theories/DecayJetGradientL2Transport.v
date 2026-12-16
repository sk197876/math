(** Kolasiński, Lemma 10.5, equation (diff-L2).
    Restricting the derivative to the ball of the interior estimate
    gives the same L^2 norm as the comparison gradient on that ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import InnerProductUP InnerMetric InnerNorm InnerNormInequalities
  EllipticL2 PartialFunctionUP PartialFunctionBasic
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureLpNormAlmostEquality
  MeasurableFunctionUP MeasurableAlmostModification TotalScalarLpUP TotalScalarLpFiniteSeminorm
  RealNormUP HilbertFormCompactness.
From MK2 Require Import DecayJetL2Norm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma mk2_10_5_elliptic_l2_transport (R : realType) (T : choiceType) (V : lmodType R)
    (Q : V -> V -> R) (hQ : is_inner_product Q) (mu : set T -> \bar R) (f g : T -> V) :
  let F := partial_function_total (fun x => (f x : inner_metric_space hQ)) in
  let G := partial_function_total (fun x => (g x : inner_metric_space hQ)) in
  let L := fun x => inner_norm hQ (f x) in
  is_measure mu -> is_measure_measurable_function mu F -> total_scalar_lp mu (2:R)%:E L ->
  measure_almost_everywhere mu [set x | f x=g x] ->
  elliptic_l2_norm mu G = (finite_total_scalar_lp_norm mu (2:R)%:E L)%:E.
Proof.
move=> F G L hm F_meas in_L2 agree.
have ae : measure_almost_equal mu F G.
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ agree)=> x same.
  exists (f x); split; first by [].
  by change (g x=f x); rewrite same.
have G_meas := @measurable_function_almost_equal R T (inner_metric_space hQ) mu hm F G F_meas ae.
have F_norm_meas := elliptic_inner_norm_measurable hm F_meas.
have G_norm_meas := elliptic_inner_norm_measurable hm G_meas.
have same_norm := @measure_lp_norm_almost_equal R T V (inner_norm hQ) (inner_norm_real_norm hQ)
  mu hm 2 F G (ler1n R 2) F_norm_meas G_norm_meas ae.
rewrite /elliptic_l2_norm -same_norm.
exact (@mk2_10_5_elliptic_l2_norm_of_length R T V Q hQ mu f hm F_meas in_L2).
Qed.
