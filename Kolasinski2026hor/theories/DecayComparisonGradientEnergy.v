(** Kolasiński, proof of Lemma 9.12. Read the squared integral
    in 8.2(t) as the square of the norm of the actual weak
    gradient. Its values agree with the classical gradient
    almost everywhere. Passing from the closed ball to the
    open ball can only decrease this integral. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm Hom HomInner FiniteCoordinates MetricClosedBalls CoveringFamilyUP
  EuclideanLebesgueDimensions EuclideanLebesgueBoxes MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction MeasureDensity ContinuousRadonDensity MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureIntegralBounds MeasureIntegralUniqueness RestrictedIntegralIdentity MeasureSubsetIntegral TopologicalBorel
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP NormDifferentialUP
  PartialFunctionUP SummableRealFunctionUP.
From MK2 Require Import Section8GradientL2 DecaySolutionPoincare.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonGradientEnergy.
Variables (R : realType) (k l : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (IP k)).
Local Notation N d := (inner_norm (IP d)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R k l)).
Local Notation H := (Hom (E k) (E l)).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation LM := (@euclidean_lebesgue_is_measure R k).
Variable r : R.
Local Notation U := (@metric_open_ball R X 0 r).
Local Notation B := (@metric_closed_ball R X 0 r).
Local Notation mu := (measure_restrict Leb U).
Local Notation norm := (finite_total_scalar_lp_norm mu (2:R)%:E).
Variables (g : E k -> E l) (Dg : X -> H).

Theorem mk2_9_12_gradient_energy_from_8_2 (a : R) :
  0 <= a ->
  measure_almost_everywhere mu
    [set x | has_norm_differential (N k) (N l) setT g x (Dg x)] ->
  total_scalar_lp mu (2:R)%:E (fun x => NH (Dg x)) ->
  (measure_with_density Leb (real_total_integrand (mk2_8_2_energy_density g)) B <= (a^+2)%:E)%E ->
  norm (fun x => NH (Dg x)) <= a.
Proof.
move=> a0 differential lp bound.
have measure_mu := measure_restrict_is_measure LM U.
pose energy := (fun x : X => (NH (Dg x))^+2).
pose value := norm (fun x => NH (Dg x)).
have value0 : 0 <= value := function_seminorm_nonnegative
  (@finite_total_scalar_lp_norm_laws R X mu measure_mu (2:R)%:E) lp.
have integral := @mk2_9_12_lp_squared_integral R k r (fun x => NH (Dg x)) lp.
have agree : measure_almost_equal mu (real_total_integrand energy)
    (real_total_integrand (mk2_8_2_energy_density g)).
  apply: (measure_almost_everywhere_mono measure_mu _ differential)=> x dx.
  exists (energy x)%:E; split; first by apply/real_total_integrand_graph.
  apply/real_total_integrand_graph.
  by rewrite /mk2_8_2_energy_density (mk2_8_2_gradientE dx) /hom_norm /energy !inner_norm_sqr.
have energy_integral := @measure_integral_almost_equal R X mu measure_mu _ _ _ integral agree.
have U_meas : measure_measurable Leb U.
  exact: euclidean_borel_measurable (open_borel_set (@metric_open_ball_open R X 0 r)).
have subset_integral := (@restricted_integral_zero_extension_iff R X Leb LM U _ _ U_meas).1 energy_integral.
pose E_measure := measure_with_density Leb (real_total_integrand (mk2_8_2_energy_density g)).
have E_is_measure : is_measure E_measure.
  apply: (@measure_with_density_is_measure R X Leb LM (real_total_integrand (mk2_8_2_energy_density g))).
  rewrite /mk2_8_2_energy_density.
  exact: (@continuous_radon_density_nonnegative R X Leb LM _ (fun x => sqr_ge0 _)).
have valueE : E_measure U = (value^+2)%:E.
  rewrite /E_measure measure_with_density_laws /measure_subset_upper_integral.
  exact: measure_upper_integral_unique (measure_upper_integral_specification _ _) subset_integral.2.1.
have U_B : U `<=` B by move=> x near; exact: ltW near.
have squares := le_trans (measure_mono E_is_measure U_B) bound.
by move: squares; rewrite valueE lee_fin ler_pXn2r ?nnegrE.
Qed.

End DecayComparisonGradientEnergy.
