(** Allard (1972), proof of 5.1(1), pp. 444–445.
    Take the two radial images of the signed variation
    moment. The difference of their closed-ray masses
    is the printed integral over B(0,t). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  RealMetricBackground MetricClosedBalls EuclideanClosedBallCompact TopologicalBorel
  MeasureUP MeasureBasic MeasurableFunctionUP MeasurePushforward MeasureDensity RadonMeasureUP RadonBorelRegularity
  BorelRegularMeasureUP RadonProperPushforward ContinuousRadonDensity MeasureStepIntegralIdentification
  DensityCharacteristicIntegral MeasurableFiniteRealParts SummableRealFunctionUP
  SummableRealArithmetic MeasureSubsetIntegral MeasureIntegralUP RealSubsetIntegralGraph PartialFunctionBasic.
From Allard Require Import AllardRadialVariationDensity AllardRadialCumulativeMeasures.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialVariationCumulative.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation S := (real_line_metric R).
Local Notation radius := (@allard_base_radius R n).
Local Notation ball := (@metric_closed_ball R X).
Variable eta : E -> E.
Variable mu : set X -> \bar R.
Local Notation moment := (allard_radial_variation_moment eta).
Local Notation positive := (fun x : X => Num.max (moment x) 0).
Local Notation negative := (fun x : X => Num.max (-moment x) 0).
Local Notation positive_density := (measure_with_density mu (real_total_integrand positive)).
Local Notation negative_density := (measure_with_density mu (real_total_integrand negative)).

Definition allard_radial_positive_variation_measure := measure_pushforward radius positive_density.
Definition allard_radial_negative_variation_measure := measure_pushforward radius negative_density.

Definition allard_radial_variation_cumulative (t : R) : R :=
  fine (allard_radial_positive_variation_measure [set s | s <= t]) -
  fine (allard_radial_negative_variation_measure [set s | s <= t]).

Hypotheses (measure_mu : is_measure mu) (radon_mu : is_radon_measure mu).
Hypothesis bounded_eta : forall x, inner_norm P (eta x) <= 1.
Hypothesis measurable_eta : forall v, is_measure_measurable_function mu
  (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x))).

Theorem allard_radial_variation_measures_radon :
  (is_measure allard_radial_positive_variation_measure /\
    is_radon_measure allard_radial_positive_variation_measure) /\
  (is_measure allard_radial_negative_variation_measure /\
    is_radon_measure allard_radial_negative_variation_measure).
Proof.
have push_radon (w : X -> R) : (forall x, 0 <= w x) ->
    is_radon_measure (measure_with_density mu (real_total_integrand w)) ->
    is_measure (measure_pushforward radius (measure_with_density mu (real_total_integrand w))) /\
    is_radon_measure (measure_pushforward radius (measure_with_density mu (real_total_integrand w))).
  move=> nonnegative_w radon_w.
  have measure_w := @measure_with_density_is_measure R X mu measure_mu _
    (@continuous_radon_density_nonnegative R X mu measure_mu w nonnegative_w).
  split; first exact: measure_pushforward_is_measure.
  exact: (proper_continuous_radon_pushforward measure_w radon_w (@metric_hausdorff R S)
    (@allard_radius_line_locally_compact R) (@allard_base_radius_continuous R n)
    (@allard_base_radius_proper R n)).
have [radon_p radon_n] := allard_radial_variation_density_radon measure_mu radon_mu
  measurable_eta bounded_eta.
split.
- apply: (push_radon _ _ radon_p)=> x; by rewrite le_max lexx orbT.
- apply: (push_radon _ _ radon_n)=> x; by rewrite le_max lexx orbT.
Qed.

Theorem allard_radial_variation_cumulativeE t :
  is_measure_subset_integral mu (ball 0 t) (real_total_integrand moment)
    (allard_radial_variation_cumulative t)%:E.
Proof.
pose A := ball 0 t.
have compact_A : compact A := @euclidean_closed_metric_ball_compact R n 0 t.
have meas_A : measure_measurable mu A.
  exact: (@borel_regular_borel_measurable R X mu measure_mu (radon_borel_regular measure_mu radon_mu)
    A (closed_borel_set (@metric_closed_ball_closed R X 0 t))).
have [radon_p radon_n] := allard_radial_variation_density_radon measure_mu radon_mu
  measurable_eta bounded_eta.
have measured := allard_radial_variation_moment_measurable measure_mu radon_mu measurable_eta.
have [meas_p meas_n] := measurable_finite_real_parts measure_mu measured.
pose restrict_w (w : X -> R) x := if `[< A x >] then w x else 0.
have restrict_iff (w : X -> R) a :
    is_measure_subset_integral mu A (real_total_integrand w) a <->
    is_measure_integral mu (real_total_integrand (restrict_w w)) a.
  apply: real_subset_integral_total.
  - by move=> x hx; rewrite /restrict_w asboolT.
  - by move=> x hx; rewrite /restrict_w asboolF.
have part_integral (w : X -> R) : (forall x, 0 <= w x) ->
    is_measure_measurable_function mu (partial_function_total (w : X -> S)) ->
    is_radon_measure (measure_with_density mu (real_total_integrand w)) ->
    is_measure_integral mu (real_total_integrand (restrict_w w))
      (fine (measure_with_density mu (real_total_integrand w) A))%:E.
  move=> nonnegative_w measurable_w radon_w.
  have nonnegative := @continuous_radon_density_nonnegative R X mu measure_mu w nonnegative_w.
  have measure_w := @measure_with_density_is_measure R X mu measure_mu _ nonnegative.
  have finite : measure_with_density mu (real_total_integrand w) A \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_w A)).
    exact: (@radon_compact_finite R X _ radon_w A compact_A).
  rewrite (fineK finite); apply/(restrict_iff w).
  exact: (@measurable_density_subset_integral R X mu _ measure_mu _ A
    (measure_with_density_laws mu _) nonnegative
    (measurable_partial_real_embedding measure_mu measurable_w) meas_A).
have nonnegative_p x : 0 <= positive x by rewrite le_max lexx orbT.
have nonnegative_n x : 0 <= negative x by rewrite le_max lexx orbT.
have hp := part_integral positive nonnegative_p meas_p radon_p.
have hn := part_integral negative nonnegative_n meas_n radon_n.
have eq_moment : (fun x => restrict_w positive x - restrict_w negative x) = restrict_w moment.
  apply: funext=> x; rewrite /restrict_w; case: asboolP=> _; last exact: subrr.
  exact: allard_radial_variation_moment_parts.
rewrite /allard_radial_variation_cumulative /allard_radial_positive_variation_measure
  /allard_radial_negative_variation_measure /measure_pushforward !allard_base_radius_lower_ray.
apply/(restrict_iff moment).
by have h := real_total_integral_subtract measure_mu hp hn; rewrite eq_moment in h.
Qed.

End AllardRadialVariationCumulative.
