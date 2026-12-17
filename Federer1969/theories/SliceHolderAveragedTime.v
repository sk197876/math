(** Federer (1969), 4.3.10, p. 447: average the moving-ball
    mass on the midpoint ball and the unit time interval. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormMetricContinuity NormMetricJointScale
  NormMetricSubtractContinuity InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  RealPower EuclideanLebesgueDimensions EuclideanBallVolume MetricClosedBalls
  TopologicalProductMaps TopologicalBorel BorelRegularMeasureUP
  RealMetricBackground LebesgueScalarMeasure IntervalBumpFunctions
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasurableFunctionUP
  CountablyMeasurableUP MeasureIntegralUP MeasureIntegralComparison MeasureIntegralUniqueness
  MeasureSubsetIntegral MeasureSubsetConstantIntegral MeasureIntegralGraphEquivalence
  RealSubsetFiniteScale MeasureDensityNullSets
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic PartialZeroExtension
  PartialExtendedOrderLoci ParameterizedIntegral SummableRealFunctionUP
  SliceHolderMovingBallFubini SliceHolderAveragedMass SliceHolderBallGeometry SliceHolderTimeIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceHolderAveragedTime.
Variable R : realType.
Variable n : nat.
Local Notation Y := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation T := (real_norm_metric_space hN).
Local Notation S := (real_line_metric R).
Local Notation B y r := (@metric_closed_ball R [the metricType R of T] y r).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (lebesgue_scalar_is_measure R).
Local Notation I := ([set t : S | t \in `[(0:R),1]]).
Local Notation alpha := (euclidean_unit_ball_volume R n).

(** Source for [slice_holder_subset_integral_ge0]: nonnegativity
    of the mass integral in Federer 4.3.10, p. 447, by
    the order comparison of 2.4.4(5), p. 82. *)
Lemma slice_holder_subset_integral_ge0 (E : choiceType) (nu : set E -> \bar R)
    (hn : is_measure nu) (A : set E) (u : partial_function E (extended_real_line R)) w :
  is_measure_subset_integral nu A u w ->
  (forall z a, A z -> partial_function_graph u z a -> (0 <= a)%E) ->
  (0 <= w)%E.
Proof.
move=> hw h0.
apply: (measure_integral_monotone hn (measure_extended_zero_integral hn) hw).
apply: (measure_almost_everywhere_mono hn _ (measurable_function_domain hw.1))=> x [a ha].
exists 0%E, a; split; first by [].
split; first exact: ha.
case: (pselect (A x))=> hx.
- exact: h0 x a hx ((@partial_function_zero_extension_on _ _ 0%E A u x a hx).1 ha).
- by move: ha; rewrite (@partial_function_zero_extension_off _ _ 0%E A u x a hx)=> ->.
Qed.

Variable mu : set T -> \bar R.
Hypotheses (hMu : is_measure mu) (hReg : is_borel_regular_measure mu)
  (hCount : measure_countably_measurable mu setT).
Variable V : set T.
Variables gamma delta : R.
Hypotheses (hGamma : 0 <= gamma) (hDelta : 0 < delta).
Hypothesis hGrowth : forall y s, 0 < s -> B y s `<=` V ->
  (mu (B y s) <= (alpha * gamma * real_power s (n%:R-1+delta))%:E)%E.

(** Source for [slice_holder_moving_centre_continuous]: continuity
    of the target centre a+t(z-a) in Federer 4.3.10, p. 447,
    used for the product set of 2.6.2(3), pp. 115–117. *)
Local Lemma slice_holder_moving_centre_continuous (a : T) :
  continuous (fun p : T*S => (a+p.2 *: (p.1-a) : T)).
Proof.
have hSub : continuous (fun p : T*S => (p.1-a : T)).
  have hPair := topological_pair_continuous (@first_projection_continuous T S)
    (@cst_continuous [the topologicalType of (T*S)%type] T a).
  move=> p; exact: continuous_comp (hPair p)
    (@real_norm_metric_subtract_continuous R Y N hN (p.1,a)).
have hScale : continuous (fun p : T*S => (p.2 *: (p.1-a) : T)).
  have hPair := topological_pair_continuous (@second_projection_continuous T S) hSub.
  move=> p; exact: continuous_comp (hPair p)
    (@real_norm_metric_joint_scale_continuous R Y N hN (p.2,p.1-a)).
have hPair := topological_pair_continuous
  (@cst_continuous [the topologicalType of (T*S)%type] T a) hScale.
move=> p; exact: continuous_comp (hPair p)
  (@real_norm_metric_add_continuous R Y N hN (a,p.2 *: (p.1-a))).
Qed.

(** Source for [slice_holder_averaged_time]: the final
    line of the time-area integral estimate in Federer
    4.3.10, p. 447. Integrate t^(delta-1) on [0,1]. *)
Lemma slice_holder_averaged_time (a c : T) (r rho : R) :
  0 < r -> 0 < rho -> B c r a -> B c (r+rho) `<=` V ->
  exists v : \bar R, is_measure_subset_integral Leb (B c r)
    (parameterized_integral L1 (fun z => partial_function_zero_extension 0%E I
      (partial_function_total (fun t => mu (B (a+t *: (z-a)) rho))))) v /\
    (v <= (alpha^+2 * gamma * rho^+n * real_power r (n%:R-1+delta) / delta)%:E)%E.
Proof.
move=> hr hRho ha hV.
have hI : @borel_set S I := closed_borel_set (@segment_closed_real R 0 1).
have hB : @borel_set T (B c r) := @closed_borel_set T _ (@metric_closed_ball_closed R T c r).
pose H t := partial_function_zero_extension 0%E (B c r)
  (partial_function_total (fun z => mu (B (a+t*:(z-a)) rho))).
have [v [hv hv']] := @slice_holder_moving_ball_fubini R n mu hMu hReg hCount
  (fun p : T*S => a+p.2*:(p.1-a)) (@slice_holder_moving_centre_continuous a)
  (B c r) I hB hI rho.
exists v; split=> //.
pose C := alpha^+2 * gamma * rho^+n * real_power r (n%:R-1+delta).
pose u (t : S) := C * real_power t (delta-1).
have hUint : is_measure_subset_integral L1 I (real_total_integrand u) (C/delta)%:E.
  case: (eqVneq C 0)=> hC.
  - have eU : u = (fun _ : S => 0) by apply: funext=> t; rewrite /u hC mul0r.
    rewrite eU hC mul0r.
    apply: (measure_integral_graph_equivalent _ (@measure_extended_zero_integral R S L1 hL1))=> t z.
    case: (pselect (I t))=> ht.
    + rewrite (@partial_function_zero_extension_on _ _ 0%E I (real_total_integrand _) t z ht)
        real_total_integrand_graph.
      by change (0%E=z <-> (0:R)%:E=z).
    + rewrite (@partial_function_zero_extension_off _ _ 0%E I _ t z ht).
      change (0%E=z <-> z=0%E).
      by split=> ->.
  - exact: (@real_subset_integral_multiply_finite_scale R S L1 hL1 I
      u (fun t => real_power t (delta-1)) delta^-1 C hC (fun _ _ => erefl _)
      (slice_holder_time_power_integral hDelta)).
apply: (measure_integral_monotone hL1 hv' hUint).
have hAE : measure_almost_everywhere L1 (~` [set (0 : S)]).
  by rewrite /measure_almost_everywhere setCK; exact: lebesgue_scalar_singleton.
apply: (measure_almost_everywhere_mono hL1 _ hAE)=> t hNZ.
case: (pselect (I t))=> ht.
- have /andP [ht0 ht1] : 0 <= t <= 1 by move: ht; rewrite /I in_itv.
  have hPos : 0 < t.
    rewrite lt_def ht0 andbT; apply/eqP=> he; apply: hNZ; exact: he.
  have hWindow y : B 0 rho y -> B (a+y+t*:(c-a)) (t*r) `<=` V.
    move=> hy.
    have hy' : B a rho (a+y).
      change (is_true (N (a-(a+y)) <= rho)).
      have ey : a-(a+y) = -y by rewrite opprD addrA subrr add0r.
      change (is_true (N (0-y) <= rho)) in hy.
      by rewrite ey -sub0r.
    exact: subset_trans (@slice_holder_shifted_ball_subset R n a c (a+y) r rho t ha hy' ht0 ht1) hV.
  have hReg' := (@slice_holder_norm_borel_regular R n mu hMu).2 hReg.
  have [w [hw hb]] := @slice_holder_averaged_mass R n mu hMu hReg' hCount V gamma delta
    hGamma hGrowth a c r rho t hr hRho hPos hWindow.
  exists w, (u t)%:E; split.
  + rewrite (@partial_function_zero_extension_on _ _ 0%E I (parameterized_integral Leb H) t w ht).
    apply/(@parameterized_integral_specification _ _ _ Leb H t w).
    exact: hw.
  + split.
    * by rewrite (@partial_function_zero_extension_on _ _ 0%E I (real_total_integrand u) t (u t)%:E ht)
        real_total_integrand_graph.
    * exact: hb.
- exists 0%E, 0%E; split; first by apply/partial_function_zero_extension_off.
  split; last exact: lexx.
  by apply/partial_function_zero_extension_off.
Qed.
End SliceHolderAveragedTime.
