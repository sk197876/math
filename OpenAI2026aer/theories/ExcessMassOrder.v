(** OpenAI (2026), Section 5.3. The Gaussian mass of the patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MeasureUP MeasureBasic
  RadonMeasureUP MeasureIntegralUP SummableRealFunctionUP
  MeasureIntegralUniqueness RadonCompactScalarIntegral FunctionLatticeUP
  CompactSupportFunctionUP CompactSupportFunctionLattice VectorVariationSupremum
  ExtendedRealBoundsUP MonotoneDaniellIntegralUP
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  TopologicalBorel BorelRegularMeasureUP RadonBorelRegularity
  MeasureIntegralGraphEquivalence FiniteDominatedNonnegativeIntegral
  RadonPositiveCompactComparison SubgraphRadonMeasureSum
  VariationMeasureIntegral MeasureBinaryAddition MeasureScaleIntegral
  VectorFunctionLattice CompactSupportRieszRepresentation
  FunctionLatticeSeminormUP DaniellIntegralUP CompactDaniellTotalVariation.
From Allard Require Import AllardRadonMeasures AllardWeakTopology
  AllardVarifoldScalings.
From Federer Require Import EuclideanLebesgueDimensions EuclideanLebesgueHaar
  EuclideanLebesgueCompactInner GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric FiniteCoordinates.
From OpenAI2026aer Require Import GaussianKernel ContactGaussianMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessMassOrder.
Variables (R : realType) (m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation V := [the metricType R of Y].
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation mv := (@euclidean_lebesgue_is_measure R m).
Local Notation rv := (@euclidean_lebesgue_radon R m).
Local Notation measure := (set Y -> \bar R).
Variables N tau : measure.
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mt : is_measure tau) (rt : is_radon_measure tau).
Variable L : R.
Hypotheses (lp : 0 < L)
  (area : forall S, (N S <= L%:E * vol S + tau S)%E).
Variables (x : Y) (s : R).
Local Notation G := (@aer_gaussian R V x s m).

(** Source for [aer_excess_mass_order]: blueprint eq:ex:moment-derivative.
    Apply the area inequality to the whole Gaussian. The
    contribution of Lebesgue measure is independent of the scale. *)
Theorem aer_excess_mass_order M H : 0 < s ->
    is_measure_integral N (real_total_integrand G) M%:E ->
    is_measure_integral tau (real_total_integrand G) H%:E ->
    M <= L+H.
Proof.
move=> sp im ih.
have ml := measure_scale_is_measure mv lp.
have rl := measure_scale_radon mv rv lp.
have ms := measure_binary_addition_is_measure ml mt.
have rs := radon_measure_binary_addition ml mt rl rt.
pose total := fun S => (measure_scale L vol S + tau S)%E.
have gn y := ltW (aer_gaussian_positive x m sp y).
have uni : is_measure_integral (measure_scale L vol)
    (real_total_integrand G) L%:E.
  have it := @aer_contact_translated_mass R m s sp x.
  have eq : (fun y => @aer_gaussian R V 0 s m (x-y)) = G.
    by apply: funext=> y; rewrite /aer_gaussian !inner_metric_distanceE
      sub0r inner_normN.
  rewrite eq in it.
  have u := @measure_scale_integral R Y vol mv L lp _ _ it.
  by rewrite mule1 in u.
have it := @variation_measure_real_integral R Y (measure_scale L vol) tau
  ml mt G L H gn uni ih.
pose F := fun y => ((G y)%:E : extended_real_line R).
have i1 : is_measure_integral total (partial_function_total F) (L+H)%:E.
  apply: (@measure_integral_graph_equivalent R Y total _ _ _ _ it)=> y z.
  exact: real_total_integrand_graph.
have i2 : is_measure_integral N (partial_function_total F) M%:E.
  apply: (@measure_integral_graph_equivalent R Y N _ _ _ _ im)=> y z.
  exact: real_total_integrand_graph.
have fp y : (0 <= F y)%E by rewrite /F lee_fin.
have one S : (N S <= 1%:E * total S)%E by rewrite mul1e; exact: area.
have [v [iv [_ le]]] := @finite_dominated_nonnegative_integral R Y total N
  ms mn (radon_borel_regular ms rs) F (L+H) 1 ltr01
  (@borel_regular_borel_measurable R Y N mn (radon_borel_regular mn rn))
  one fp i1.
by rewrite (measure_integral_unique iv i2) mul1e lee_fin in le.
Qed.
End ExcessMassOrder.
