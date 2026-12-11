(** Allard (1972), proof of 5.1(1), p. 445.
    The logarithmic rate of the integrating factor is
    the quotient of the actual cumulative functions.
    It is measurable, and on a compact radial
    interval the variation bound gives summability. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure
  EuclideanLebesgueHaar StieltjesDaniellIntegral IntervalBumpFunctions
  MeasureUP MeasureBasic RadonMeasureUP RadonBorelRegularity MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  MeasurableGraphEquivalence MeasurableRealArithmetic MeasurableTotalBasic
  MeasurableRealEmbedding MeasurableZeroExtension BorelFunctionBasic BVCurveMeasurable
  BorelRegularMeasureUP ExtendedRealOrderTopology ExtendedFiniteProjectionBorel RealReciprocalBorel
  CharacteristicFunctionUP CharacteristicFunctionConstruction BoundedSubsetSummability.
From Allard Require Import AllardRadialCumulativeTest AllardRadialCumulativeDensity AllardRadialDerivativeCumulative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialRateIntegrability.
Variable R : realType.
Local Notation S := (real_line_metric R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation C := (@allard_closed_ray_cumulative R).
Local Notation meas f := (@is_measure_measurable_function R S [the topologicalType of S] lambda (partial_function_total f)).
Local Notation radial beta :=
  (is_measure beta /\ is_radon_measure beta /\ beta [set t : S | t < 0] = 0%E).
Variables mass pos neg : set S -> \bar R.
Local Notation rate := (fun t : S => (C pos t-C neg t)/(t*C mass t)).

Theorem allard_radial_logarithmic_rate_measurable :
  radial mass -> radial pos -> radial neg ->
  is_measure_measurable_function lambda (real_total_integrand rate).
Proof.
move=> mass_radial pos_radial neg_radial.
have meas_cumulative beta : radial beta -> meas (fun t : S => (C beta t : S)).
  move=> [hm [hr negative_null]].
  have extended := allard_radial_cumulative_density_measurable hm hr negative_null.
  have total_extended : @is_measure_measurable_function R S (extended_real_line R) lambda
      (partial_function_total (fun t : S => (C beta t)%:E)).
    apply: (@measurable_function_graph_equivalent R S (extended_real_line R) lambda _ _ _ extended)=> t z.
    by rewrite real_total_integrand_graph.
  have h := @measurable_total_borel_postcomposition R S (extended_real_line R) S lambda hL
    (fun t : S => (C beta t)%:E) (fun u => (fine u : S)) total_extended
    (@extended_finite_projection_borel R).
  have eq_value : (fun t : S => (fine (C beta t)%:E : S)) = (fun t : S => (C beta t : S)).
    by apply: funext=> t; reflexivity.
  by rewrite eq_value in h.
have measurable_subtract (f g : S -> S) : meas f -> meas g -> meas (fun t : S => (f t-g t : S)).
  move=> mf mg.
  apply: (@measurable_function_graph_equivalent R S S lambda
    (partial_real_function_subtract (partial_function_total f) (partial_function_total g))).
  - move=> t z; split.
    + by move=> [[u v] [[<- <-] he]].
    + by move=> he; exists (f t,g t); split; [split |].
  - exact (@measurable_real_function_subtract R S lambda hL _ _ mf mg).
have measurable_multiply (f g : S -> S) : meas f -> meas g -> meas (fun t : S => (f t*g t : S)).
  move=> mf mg.
  apply: (@measurable_function_graph_equivalent R S S lambda
    (partial_real_function_multiply (partial_function_total f) (partial_function_total g))).
  - move=> t z; split.
    + by move=> [[u v] [[<- <-] he]].
    + by move=> he; exists (f t,g t); split; [split |].
  - exact (@measurable_real_function_multiply R S lambda hL _ _ mf mg).
have meas_id : meas (fun t : S => t).
  apply: (@borel_map_measure_measurable R S S lambda _ hL (lebesgue_scalar_borel_regular R)).
  by apply: continuous_borel_function=> t; exact: cvg_id.
have numerator := measurable_subtract _ _ (meas_cumulative pos pos_radial) (meas_cumulative neg neg_radial).
have denominator := measurable_multiply _ _ meas_id (meas_cumulative mass mass_radial).
have reciprocal := @measurable_total_borel_postcomposition R S S S lambda hL
  (fun t => (t*C mass t:S)) (fun t => (t^-1:S)) denominator (@real_reciprocal_borel R).
have h := measurable_total_real_embedding hL (measurable_multiply _ _ numerator reciprocal).
apply: (measurable_function_graph_equivalent _ h)=> t z.
by rewrite real_total_integrand_graph.
Qed.

Theorem allard_radial_logarithmic_rate_summable (r s M : R) :
  radial mass -> radial pos -> radial neg -> 0 <= M ->
  (forall t : S, t \in (`[r,s])%R -> `|rate t| <= M) ->
  is_measure_summable lambda (partial_function_zero_extension 0%E
    [set t : S | (r <= t) && (t <= s)] (real_total_integrand rate)).
Proof.
move=> mass_radial pos_radial neg_radial M0 bounded.
pose A := [set t : S | (r <= t) && (t <= s)].
pose f := real_total_integrand rate.
pose g := partial_function_zero_extension 0%E A f.
have radon_L := allard_scalar_lebesgue_radon R.
have compact_A : @compact S A := @segment_compact R r s.
have measurable_A := radon_compact_measurable hL radon_L compact_A.
have finite_A := radon_compact_finite radon_L compact_A.
have [chi spec] := @characteristic_function_exists R S A.
have meas_g := @measurable_zero_extension R S (extended_real_line R) lambda hL 0%E A f
  measurable_A (allard_radial_logarithmic_rate_measurable mass_radial pos_radial neg_radial).
apply: (@bounded_supported_partial_summable R S lambda g A chi M hL measurable_A finite_A spec M0 meas_g).
apply: (measure_almost_everywhere_mono hL _ (measure_almost_everywhere_true hL))=> t _.
case: (pselect (A t))=> inside.
- exists (rate t); split.
  + by rewrite /g partial_function_zero_extension_graph; left; split; [exact: inside | rewrite /f real_total_integrand_graph].
  + rewrite (characteristic_on_set spec inside) mulr1.
    by apply: bounded; rewrite in_itv.
- exists 0; split.
  + by rewrite /g partial_function_zero_extension_graph; right; split.
  + by rewrite (characteristic_off_set spec inside) mulr0 normr0.
Qed.

End RadialRateIntegrability.
