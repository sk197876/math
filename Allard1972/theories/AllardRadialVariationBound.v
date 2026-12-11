(** Allard (1972), proof of 5.1(1), p. 445.
    The variation moment on the closed ball of radius
    t is bounded in absolute value by t times the
    variation mass of the same ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities MetricClosedBalls EuclideanClosedBallCompact RealMetricBackground
  MeasureUP MeasureBasic RadonMeasureUP RadonBorelRegularity MeasurableFunctionUP
  MeasureSubsetIntegral SummableRealFunctionUP PartialFunctionUP MeasureIntegralAbsolute
  PartialAbsolutePartsGraph SubsetAbsoluteIntegral SubsetIntegralUpperConstant.
From Allard Require Import AllardRadialVariationDensity AllardRadialVariationCumulative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialVariationBound.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Variables (mu : set X -> \bar R) (eta : E -> E).
Local Notation moment := (allard_radial_variation_moment eta).
Local Notation cumul := (allard_radial_variation_cumulative eta mu).

Theorem allard_radial_variation_cumulative_bound (t : R) :
  is_measure mu -> is_radon_measure mu ->
  (forall x, N (eta x) <= 1) ->
  (forall v, is_measure_measurable_function mu
    (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))) ->
  0 < t -> `|cumul t| <= t * fine (mu (@metric_closed_ball R X 0 t)).
Proof.
move=> measure_mu radon_mu bounded_eta measurable_eta positive_t.
pose A := @metric_closed_ball R X 0 t.
have compact_A := @euclidean_closed_metric_ball_compact R n 0 t.
have measurable_A := radon_compact_measurable measure_mu radon_mu compact_A.
have finite_A : mu A \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_mu A)).
  exact: (@radon_compact_finite R X mu radon_mu A compact_A).
have integral := allard_radial_variation_cumulativeE measure_mu radon_mu bounded_eta measurable_eta t.
have [J [abs_integral abs_bound]] := subset_integral_absolute_bound measure_mu integral.
have point_bound x : A x -> `|moment x| <= t.
  move=> hx.
  have size_x : N x <= t.
    change (is_true (N (0-x) <= t)) in hx.
    by move: hx; rewrite sub0r inner_normN.
  apply: le_trans (@inner_cauchy R E _ P x (eta x)) _.
  rewrite -[leRHS]mulr1.
  exact: ler_pM (inner_norm_nonnegative P x) (inner_norm_nonnegative P (eta x)) size_x (bounded_eta x).
have absolute := @subset_integral_positive_constant_upper_bound R X mu measure_mu A
  (partial_extended_function_absolute_value (real_total_integrand moment)) J t measurable_A positive_t.
have upper_abs x j : A x ->
    partial_function_graph (partial_extended_function_absolute_value (real_total_integrand moment)) x j ->
    (j <= t%:E)%E.
  move=> hx [v [hv <-]].
  by move/real_total_integrand_graph: hv=> <-; rewrite abse_EFin lee_fin; exact: point_bound.
have estimate := le_trans abs_bound (absolute upper_abs abs_integral).
by move: estimate; rewrite -(fineK finite_A) -EFinM lee_fin.
Qed.

End RadialVariationBound.
