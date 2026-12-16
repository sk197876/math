(** Kolasiński, Lemma 9.17. The bounded measurable gradient
    error has a finite squared integral on the test ball and
    on each measurable sheet base inside it. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology normedtype num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts Hom
  InnerMetric InnerNorm InnerNormedTopology EllipticSystemForms EuclideanLebesgueDimensions RealMetricBackground
  ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  RestrictedAlmostEverywhere RestrictedIntegralIdentity MeasureNonnegativeIntegral MeasureIntegralBounds MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralComparison MeasureIntegralGraphEquivalence PositiveCharacteristicMeasurability RealTotalCharacteristicBounds
  SummableRealFunctionUP MeasurableFunctionUP MeasurableGraphEquivalence PartialFunctionUP PartialFunctionBasic
  BorelFunctionBasic MeasurablePostcomposition MeasureStepIntegralIdentification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayFiniteGradientEnergy.
Variables (R : realType) (m k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation IP := (@euclidean_hom_inner_productP R m k).
Local Notation W := (inner_metric_space IP).
Local Notation NH := (inner_norm IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (A : set X) (F : X -> W) (C : R).
Local Notation mu := (measure_restrict Leb A).
Local Notation square := (fun x : X => (NH (F x))^+2).

Theorem mk2_9_17_finite_gradient_energy :
  measure_measurable Leb A -> (Leb A < +oo)%E -> 0 <= C ->
  is_measure_measurable_function mu (partial_function_total F) ->
  (forall x, A x -> NH (F x) <= C) ->
  exists e : R, 0 <= e /\ is_elliptic_gradient_square A F e.
Proof.
move=> measured_A finite_A C0 measured_F bound_F.
have LM := euclidean_lebesgue_is_measure R m.
have measure_mu := measure_restrict_is_measure LM A.
have square_cont : continuous (fun F' : W => ((NH F')^+2 : real_line_metric R)).
  have norm_cont : continuous (fun F' : W => (`|F'| : R^o)) := norm_continuous.
  have -> : (fun F' : W => ((NH F')^+2 : real_line_metric R))=(fun F' : W => NH F'*NH F').
    by apply: funext=> F'; rewrite expr2.
  move=> F'.
  exact: cvgM (norm_cont F') (norm_cont F').
have squared_scalar := @measurable_function_borel_postcomposition R X W (real_line_metric R) mu measure_mu
  (partial_function_total F) (fun F' => (NH F')^+2) measured_F (continuous_borel_function square_cont).
have squared := measurable_partial_real_embedding measure_mu squared_scalar.
have measurable_square : is_measure_measurable_function mu (real_total_integrand square).
  apply: (measurable_function_graph_equivalent _ squared)=> x y.
  rewrite real_total_integrand_graph.
  change ((exists a, (exists U : W, F x=U /\ (NH U)^+2=a) /\ a%:E=y) <-> (square x)%:E=y).
  by split=> [[a [[U [<- <-]] h]]|h]; [exact: h|exists (square x); split; first exists (F x)].
have [integral nonnegative] := @nonnegative_measurable_function_integral R X mu measure_mu _ measurable_square
  (@real_total_nonnegative_almost R X mu measure_mu square (fun _ => sqr_ge0 _)).
pose a := measure_lower_integral mu (real_total_integrand square).
have constant := @nonnegative_extended_constant_integral R X mu measure_mu (C^+2)%:E
  (ltac:(by rewrite lee_fin; exact: sqr_ge0 _) : (0 <= (C^+2)%:E)%E).
have energy_bound : (a <= (C^+2)%:E*mu setT)%E.
  apply: (@measure_integral_monotone R X mu measure_mu _ _ _ _ integral constant).
  apply/(restricted_almost_everywhere_iff Leb A).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> x _ Ax.
  exists (square x)%:E,(C^+2)%:E; split; first by rewrite real_total_integrand_graph.
  split; first by [].
  rewrite lee_fin.
  exact: (@lerXn2r R 2 _ _ (inner_norm_nonnegative IP _) C0 (bound_F x Ax)).
have mass0 : (0 <= Leb A)%E := measure_nonnegative LM A.
have mass_fin : Leb A \is a fin_num by rewrite (ge0_fin_numE mass0).
have finite : a \is a fin_num.
  rewrite (ge0_fin_numE nonnegative).
  apply: le_lt_trans energy_bound _.
  by rewrite /measure_restrict setIT -(fineK mass_fin) -EFinM ltry.
exists (fine a); split; first exact: fine_ge0 nonnegative.
have transferred := (@restricted_integral_zero_extension_iff R X Leb LM A _ _ measured_A).1 integral.
change (is_measure_subset_integral Leb A (real_total_integrand square) (fine a)%:E).
by rewrite (fineK finite); exact: transferred.
Qed.

End DecayFiniteGradientEnergy.
