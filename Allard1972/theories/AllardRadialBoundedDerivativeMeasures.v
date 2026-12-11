(** Allard (1972), proof of 5.1(1), p. 445.
    A bounded measurable derivative has positive and negative
    Radon density measures for the scalar integration by parts. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure EuclideanLebesgueHaar
  IntervalBumpFunctions StieltjesDaniellIntegral
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP RadonBorelRegularity
  MeasureDensity MeasureDensityUP NonnegativeDensitySetUpperBound CountableRadonDensity
  BorelRegularMeasureUP PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci MeasurableFunctionUP
  MeasurableFiniteRealParts MeasurableRealEmbedding MeasurableGraphEquivalence SummableRealFunctionUP
  RealFiniteDensityIntegral ExtendedRealOrderTopology.
From Allard Require Import AllardRadialDerivativeCumulative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialBoundedDerivativeMeasures.
Variable R : realType.
Local Notation S := (real_line_metric R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Variable d : S -> R.
Local Notation p := (fun x : S => Num.max (d x) 0).
Local Notation q := (fun x : S => Num.max (-d x) 0).
Local Notation P := (allard_radial_positive_derivative d).
Local Notation Q := (allard_radial_negative_derivative d).

Theorem allard_radial_bounded_derivative_measures (M : R) :
  0 < M -> (forall x, `|d x| <= M) ->
  @is_measure_measurable_function R S S lambda (partial_function_total d) ->
  [ /\ (is_measure P /\ is_radon_measure P),
    (is_measure Q /\ is_radon_measure Q),
    is_measure_measurable_function lambda (real_total_integrand p) &
    is_measure_measurable_function lambda (real_total_integrand q) ].
Proof.
move=> M0 bounded meas_d.
have [mp mq] := @measurable_finite_real_parts R S lambda hL d meas_d.
have meas_p : is_measure_measurable_function lambda (real_total_integrand p).
  apply: (measurable_function_graph_equivalent _ (measurable_total_real_embedding hL mp))=> t z.
  by rewrite real_total_integrand_graph.
have meas_q : is_measure_measurable_function lambda (real_total_integrand q).
  apply: (measurable_function_graph_equivalent _ (measurable_total_real_embedding hL mq))=> t z.
  by rewrite real_total_integrand_graph.
have radon_lambda := allard_scalar_lebesgue_radon R.
have [open_layers compact_superset cover_layers] := @real_interval_cover R.
pose W := @real_interval_sequence R.
have compact_choice j : exists K : set S, compact K /\ W j `<=` K.
  by have [K compact_K subset_K] := compact_superset j; exists K.
have [K compact_K] := choice compact_choice.
have cover_W : setT `<=` \bigcup_j W j.
  by move=> x _; have [j hx] := cover_layers x; exists j.
have cover_K : setT `<=` \bigcup_j K j.
  by move=> x /cover_W [j _ hx]; exists j=> //; exact: (compact_K j).2 x hx.
have law (w : S -> R) :
    (forall x, 0 <= w x <= M) ->
    is_measure_measurable_function lambda (real_total_integrand w) ->
    is_measure (measure_with_density lambda (real_total_integrand w)) /\
    is_radon_measure (measure_with_density lambda (real_total_integrand w)).
  move=> bound_w measure_w.
  pose D := measure_with_density lambda (real_total_integrand w).
  have nonnegative : measure_almost_everywhere lambda (partial_extended_nonnegative_locus (real_total_integrand w)).
    apply: (measure_almost_everywhere_mono hL _ (measure_almost_everywhere_true hL))=> t _.
    by exists (w t)%:E; split; [rewrite real_total_integrand_graph | rewrite lee_fin; exact: (andP (bound_w t)).1].
  split; first exact: (@measure_with_density_is_measure R S lambda hL (real_total_integrand w) nonnegative).
  apply: (@countable_compact_finite_radon_density R S lambda D hL radon_lambda (real_total_integrand w)
    K W (measure_with_density_laws lambda _) measure_w nonnegative _ (fun j => (compact_K j).1)
    open_layers (fun j => (compact_K j).2) cover_K cover_W).
  move=> B compact_B.
  have local_bound (t : S) : B t -> ((w t)%:E <= M%:E)%E.
    by move=> _; rewrite lee_fin; exact: (andP (bound_w t)).2.
  have h := @nonnegative_density_set_upper_bound R S lambda D hL (fun t => (w t)%:E) B M
    (borel_regular_is_regular hL (lebesgue_scalar_borel_regular R))
    (real_finite_density_total_laws (measure_with_density_laws lambda (real_total_integrand w)))
    M0 local_bound.
  apply: le_lt_trans h _.
  have finite_B : lambda B \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative hL B)).
    exact: (@radon_compact_finite R S lambda radon_lambda B compact_B).
  by rewrite -(fineK finite_B) -EFinM ltry.
have bound_p x : 0 <= p x <= M.
  rewrite le_max lexx orbT ge_max (ltW M0) andbT.
  exact: le_trans (ler_norm _) (bounded x).
have bound_q x : 0 <= q x <= M.
  rewrite le_max lexx orbT ge_max (ltW M0) andbT.
  by apply: le_trans (ler_norm (-d x)) _; rewrite normrN.
split.
- exact (@law p bound_p meas_p).
- exact (@law q bound_q meas_q).
- exact: meas_p.
- exact: meas_q.
Qed.

End RadialBoundedDerivativeMeasures.
