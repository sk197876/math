(** Allard (1972), proof of 5.1(1), pp. 444–445.
    The nonnegative closed-ray cumulative functions
    are locally bounded, so their Lebesgue densities
    give Radon measures for the scalar distribution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology
  LebesgueScalarMeasure EuclideanLebesgueHaar StieltjesDaniellIntegral
  CountableOrderIntervals TopologicalBorel StructureBorelOrderCriterion SobolevTaylorMeasurability
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP MeasureDensity
  CountableRadonDensity NonnegativeDensitySetUpperBound RealFiniteDensityIntegral
  MeasurableFunctionUP MeasurableGraphEquivalence PartialFunctionUP PartialFunctionBasic SummableRealFunctionUP.
From Allard Require Import AllardRadialCumulativeFiniteness AllardRadialCumulativeTest
  AllardRadialDerivativeCumulative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialCumulativeDensity.
Variable R : realType.
Local Notation S := (real_line_metric R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation measure_lambda := (@lebesgue_scalar_is_measure R).
Variable beta : set S -> \bar R.
Hypotheses (measure_beta : is_measure beta) (radon_beta : is_radon_measure beta).
Hypothesis negative_null : beta [set x : S | x < 0] = 0%E.
Local Notation g := (@allard_closed_ray_cumulative R beta).
Local Notation D := (measure_with_density lambda (real_total_integrand g)).

Lemma allard_closed_ray_cumulative_monotone s t : s <= t -> g s <= g t.
Proof.
move=> ordered.
have mass_le := @measure_mono R S beta measure_beta [set x : S | x <= s] [set x : S | x <= t]
  (fun x hx => le_trans hx ordered).
have s_value := (allard_radial_cumulative_finite measure_beta radon_beta negative_null s).1.
have t_value := (allard_radial_cumulative_finite measure_beta radon_beta negative_null t).1.
by rewrite s_value t_value lee_fin in mass_le.
Qed.

Lemma allard_closed_ray_cumulative_nonnegative s : 0 <= g s.
Proof.
have mass_ge := measure_nonnegative measure_beta [set x : S | x <= s].
by rewrite (allard_radial_cumulative_finite measure_beta radon_beta negative_null s).1 lee_fin in mass_ge.
Qed.

Theorem allard_radial_cumulative_density_measurable :
  is_measure_measurable_function lambda (real_total_integrand g).
Proof.
apply: (@measurable_function_graph_equivalent R S (extended_real_line R) lambda
  (partial_function_total (fun t : S => (g t)%:E)) _).
- by move=> t v; rewrite real_total_integrand_graph.
apply: (@sobolev_borel_total_measurable R S (extended_real_line R) lambda measure_lambda
  (borel_regular_borel_measurable measure_lambda (lebesgue_scalar_borel_regular R)) (fun x => (g x)%:E)).
apply: structure_borel_from_strict_superlevels=> c.
pose A := [set x : S | c < g x].
change (borel_set A).
have upward x y : A x -> x <= y -> A y.
  by move=> hx hxy; exact: (lt_le_trans hx (allard_closed_ray_cumulative_monotone hxy)).
case: (pselect (exists x, A x /\ forall y, A y -> x <= y))=> [[x [hx least]]|no_least].
- have -> : A = [set y : S | x <= y].
    by apply/seteqP; split=> y; [exact: least | exact: upward hx].
  apply: closed_borel_set.
  have -> : [set y : S | x <= y] = ~` [set y : S | y < x].
    by apply/seteqP; split=> y; rewrite /= leNgt; move/negP.
  exact: (open_closedC (order_strict_lower_ray_open (x : S))).
- have -> : A = \bigcup_(x in A) [set y : S | x < y].
    apply/seteqP; split=> y.
    + move=> hy; case: (pselect ((\bigcup_(x in A) [set y : S | x < y]) y))=> // not_union.
      exfalso.
      apply: no_least; exists y; split; first exact: hy.
      move=> x hx; rewrite leNgt; apply/negP=> hxy.
      by apply: not_union; exists x.
    + move=> [x hx hxy]; exact: upward hx (ltW hxy).
  apply: open_borel_set; apply: bigcup_open=> x _.
  exact: (order_strict_upper_ray_open (x : S)).
Qed.

Theorem allard_radial_cumulative_density_radon : is_measure D /\ is_radon_measure D.
Proof.
have nonnegative : measure_almost_everywhere lambda (partial_extended_nonnegative_locus (real_total_integrand g)).
  apply: (measure_almost_everywhere_mono measure_lambda _ (measure_almost_everywhere_true measure_lambda))=> t _.
  exists (g t)%:E; split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin; exact: allard_closed_ray_cumulative_nonnegative.
split; first exact: (measure_with_density_is_measure measure_lambda nonnegative).
have [open_layers compact_superset cover_layers] := @real_interval_cover R.
pose W := @real_interval_sequence R.
have compact_choice j : exists K : set S, compact K /\ W j `<=` K.
  by have [K compact_K subset_K] := compact_superset j; exists K.
have [K compact_K] := choice compact_choice.
have cover_W : setT `<=` \bigcup_j W j.
  by move=> x _; have [j hx] := cover_layers x; exists j.
have cover_K : setT `<=` \bigcup_j K j.
  by move=> x /cover_W [j _ hx]; exists j=> //; exact: (compact_K j).2 x hx.
have compact_finite C : compact C -> (D C < +oo)%E.
  move=> compact_C.
  have [b hb] := @compact_real_bounded R C compact_C.
  have upper x : C x -> ((g x)%:E <= (g b+1)%:E)%E.
    move=> hx; rewrite lee_fin.
    have last : g b <= g b+1 by rewrite lerDl ler01.
    apply: le_trans _ last.
    apply: allard_closed_ray_cumulative_monotone.
    exact: le_trans (ler_norm _) (hb x hx).
  have positive_bound : 0 < g b+1.
    by apply: lt_le_trans ltr01 _; rewrite lerDr allard_closed_ray_cumulative_nonnegative.
  have h := @nonnegative_density_set_upper_bound R S lambda D measure_lambda
    (fun t => (g t)%:E) C (g b+1) (borel_regular_is_regular measure_lambda (lebesgue_scalar_borel_regular R))
    (real_finite_density_total_laws (measure_with_density_laws lambda (real_total_integrand g))) positive_bound upper.
  apply: le_lt_trans h _.
  have finite_C : lambda C \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_lambda C)).
    exact: (radon_compact_finite (allard_scalar_lebesgue_radon R) compact_C).
  by rewrite -(fineK finite_C) -EFinM ltry.
exact: (@countable_compact_finite_radon_density R S lambda D measure_lambda
  (allard_scalar_lebesgue_radon R) (real_total_integrand g) K W (measure_with_density_laws lambda _)
  allard_radial_cumulative_density_measurable nonnegative compact_finite
  (fun j => (compact_K j).1) open_layers (fun j => (compact_K j).2) cover_K cover_W).
Qed.

End RadialCumulativeDensity.
