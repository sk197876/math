(** O'Neil (1963), Definition 1.2 and Corollary 1.6.
    The primitive of the decreasing rearrangement on a
    finite initial interval is absolutely continuous and
    its derivative is the rearranged density. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval ring lra.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension NonnegativeSubsetIntegralComparison SubsetIntegralNullReplacement
  MeasurableFunctionUP SummableSubsetRestriction SummablePrimitiveAbsoluteContinuity SummablePrimitiveDifferentiation
  RealAbsoluteContinuityUP RealCurveDerivativeUP RealCurvePolynomialDerivatives LocalRealDerivativeAgreement
  LebesgueScalarMeasure EuclideanLebesgueBoxes.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageMonotone
  RearrangedPositiveDensity RearrangedPositiveDensityLaws.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedPrimitive.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R) (f : X -> R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation star := (@oneil_1_2_rearrangement R X mu f).
Local Notation avg := (@oneil_1_2_rearranged_average R X mu f).
Local Notation density := (@oneil_1_5_positive_rearranged_density R X mu f).
Local Notation D := (partial_function_total (fun t : R => (density t : extended_real_line R))).
Local Notation Star := (partial_function_total (fun t : R => (star t : extended_real_line R))).
Local Notation I t := [set u : R | u \in `]0,t[].
Local Notation C t := (`[0,t]%classic : set R).
Local Notation P t := (fine (measure_subset_upper_integral L (C t) D)).

Theorem oneil_1_2_rearranged_primitive (b : R) :
  is_measure mu -> (forall c, measure_measurable mu [set x | c < `|f x|]) ->
  0 < b -> (avg b < +oo)%E ->
  (forall t, 0 <= t -> t <= b -> is_measure_subset_integral L (C t) D (P t)%:E) /\
  (forall t, 0 < t -> t <= b -> avg t=(t^-1*P t)%:E) /\
  is_absolutely_continuous_real_curve (fun t => P t) 0 b /\
  measure_almost_everywhere_on L (C b) [set t | has_real_curve_derivative (fun u => P u) t (fine (density t))].
Proof.
move=> measure_mu levels b0 finite_b.
have measured := @oneil_1_5_positive_rearranged_density_measurable R X mu f measure_mu levels.
have density0 t : (0 <= density t)%E.
  by rewrite /oneil_1_5_positive_rearranged_density; case: ifP=> _; [exact: oneil_1_2_rearrangement_nonnegative|exact: lexx].
have boundary_null t : L ([set (0:R)] `|` [set t])=0%E.
  exact: (measure_null_union LM (lebesgue_scalar_singleton 0) (lebesgue_scalar_singleton t)).
have same_intervals t x : ~ ([set (0:R)] `|` [set t]) x -> (I t x <-> C t x).
  move=> off; have x0 : x != 0 by apply/eqP=> eq; apply: off; by left.
  have xt : x != t by apply/eqP=> eq; apply: off; by right.
  change (is_true ((0 < x) && (x < t)) <-> is_true ((0 <= x) && (x <= t))).
  split=> /andP[lower upper]; apply/andP; split.
  - exact: ltW lower.
  - exact: ltW upper.
  - by rewrite lt_neqAle eq_sym x0 lower.
  by rewrite lt_neqAle xt upper.
have positive_on_I t x : I t x -> 0 < x.
  by rewrite /mkset in_itv /= => /andP[].
have original_integral t : 0 < t -> (t%:E*avg t)%E=measure_subset_upper_integral L (I t) D.
  move=> t0; rewrite /oneil_1_2_rearranged_average muleA -EFinM mulfV ?gt_eqF // mul1e.
  by rewrite (@oneil_1_5_positive_rearranged_density_subset R X mu f (I t) (positive_on_I t)).
have [mass_b [I_b mass_b0]] := @nonnegative_total_subset_integral_exists R R L LM (I b)
  (fun t : R => (density t : extended_real_line R))
  (@lebesgue_scalar_open_interval_measurable R 0 b) measured density0.
have J_b := @subset_integral_null_replacement R R L D (I b) (C b) ([set (0:R)] `|` [set b])
  mass_b LM (boundary_null b) (same_intervals b) I_b.
have exact_b : mass_b=(b%:E*avg b)%E.
  rewrite original_integral //.
  exact: esym (measure_upper_integral_unique (measure_upper_integral_specification _ _) I_b.2.1).
have avg_b0 := le_trans (@oneil_1_2_rearrangement_nonnegative R X mu f b)
  (@oneil_1_2_rearrangement_below_average R X mu f b b0).
have fin_avg_b : avg b \is a fin_num by rewrite (ge0_fin_numE avg_b0).
have fin_mass_b : mass_b \is a fin_num.
  by rewrite exact_b -(fineK fin_avg_b) -EFinM.
pose D_b := partial_function_zero_extension (0 : extended_real_line R) (C b) D.
have summable_b : is_measure_summable L D_b.
  exists (fine mass_b); by rewrite (fineK fin_mass_b); exact J_b.
have prefix_match t : t <= b -> forall x y,
    partial_function_graph (partial_function_zero_extension (0 : extended_real_line R) (C t) D_b) x y <->
    partial_function_graph (partial_function_zero_extension (0 : extended_real_line R) (C t) D) x y.
  move=> tb x y; case: (pselect (C t x))=> xt.
  - have xb : C b x.
      move: xt; rewrite !set_itvcc=> /andP[lower upper]; apply/andP; split; last exact: le_trans upper tb.
      exact lower.
    by rewrite !(partial_function_zero_extension_on _ _ _ xt) /D_b (partial_function_zero_extension_on _ _ _ xb).
  by rewrite !(partial_function_zero_extension_off _ _ _ xt).
have closed_values t : t <= b -> is_measure_subset_integral L (C t) D (P t)%:E.
  move=> tb.
  have [a ha] := @summable_measurable_zero_extension R R L LM (C t) D_b
    (lebesgue_scalar_segment_measurable 0 t) summable_b.
  have exact_value := @measure_integral_graph_equivalent R R L _ _ a%:E (prefix_match t tb) ha.
  have value : measure_subset_upper_integral L (C t) D = a%:E :=
    measure_upper_integral_unique (measure_upper_integral_specification _ _) exact_value.2.1.
  by rewrite value.
have prefix_b t : 0 <= t -> t <= b -> is_measure_subset_integral L (C t) D_b (P t)%:E.
  move=> t0 tb; apply: (@measure_integral_graph_equivalent R R L _ _ _ _ (closed_values t tb))=> x y.
  exact: iff_sym (prefix_match t tb x y).
split; first by move=> t _; exact: closed_values.
split.
  move=> t t0 tb.
  have inside := @subset_integral_null_replacement R R L D (C t) (I t) ([set (0:R)] `|` [set t])
    (P t)%:E LM (boundary_null t) (fun x off => iff_sym (same_intervals t x off)) (closed_values t tb).
  have value : (t%:E*avg t)%E=(P t)%:E.
    rewrite original_integral //.
    exact: (measure_upper_integral_unique (measure_upper_integral_specification _ _) inside.2.1).
  have scaled := congr1 (fun z : \bar R => ((t^-1)%:E*z)%E) value.
  by rewrite muleA -!EFinM mulVf ?gt_eqF // mul1e in scaled.
split.
  exact: (@summable_primitive_absolute_continuity R D_b (fun t => P t) 0 b summable_b prefix_b).
have derivative := @summable_primitive_derivative_almost_everywhere R D_b (fun t => P t) 0 b
  summable_b prefix_b.
apply/(measure_almost_everywhere_on_implication _ _ _).
apply: (measure_almost_everywhere_mono LM _ ((measure_almost_everywhere_on_implication _ _ _).1 derivative))=> t data in_C.
have [v [diff value]] := data in_C.
rewrite /D_b (partial_function_zero_extension_on _ _ _ in_C) in value.
have equal : density t=v%:E := value.
change (has_real_curve_derivative (fun u => P u) t (fine (density t))).
rewrite equal; exact diff.
Qed.

Theorem oneil_1_2_finite_average_and_density (b : R) :
  is_measure mu -> (forall c, measure_measurable mu [set x | c < `|f x|]) ->
  0 < b -> (avg b < +oo)%E ->
  (forall t, 0 < t -> avg t \is a fin_num) /\ (forall t, density t \is a fin_num).
Proof.
move=> measure_mu levels b0 finite_b.
have avg_finite t : 0 < t -> avg t \is a fin_num.
  move=> t0; case: (leP t b)=> scale.
  - have value := (@oneil_1_2_rearranged_primitive b measure_mu levels b0 finite_b).2.1.
    by rewrite (value t t0 scale).
  have nonnegative := le_trans (@oneil_1_2_rearrangement_nonnegative R X mu f t)
    (@oneil_1_2_rearrangement_below_average R X mu f t t0).
  rewrite (ge0_fin_numE nonnegative).
  exact: le_lt_trans (@oneil_1_2_rearranged_average_antitone R X mu f b t measure_mu levels b0 (ltW scale)) finite_b.
split; first exact avg_finite.
move=> t; rewrite /oneil_1_5_positive_rearranged_density; case: ifP=> t0 //.
rewrite (ge0_fin_numE (@oneil_1_2_rearrangement_nonnegative R X mu f t)).
apply: le_lt_trans (@oneil_1_2_rearrangement_below_average R X mu f t t0) _.
by rewrite -(fineK (avg_finite t t0)) ltry.
Qed.

Theorem oneil_1_6_rearranged_average_derivative (b : R) :
  is_measure mu -> (forall c, measure_measurable mu [set x | c < `|f x|]) ->
  0 < b -> (avg b < +oo)%E ->
  measure_almost_everywhere_on L (C b) [set t | 0 < t -> has_real_curve_derivative
    (fun u => fine (avg u)) t (t^-1*(fine (density t)-fine (avg t)))].
Proof.
move=> measure_mu levels b0 finite_b.
have [finite _] := @oneil_1_2_finite_average_and_density b measure_mu levels b0 finite_b.
have derivative := (@oneil_1_2_rearranged_primitive b measure_mu levels b0 finite_b).2.2.2.
have formula t : 0 < t -> fine (avg t)=t^-1*P t.
  move=> t0; have finite_t : (avg t < +oo)%E by rewrite -(fineK (finite t t0)) ltry.
  have average := (@oneil_1_2_rearranged_primitive t measure_mu levels t0 finite_t).2.1.
  by rewrite (average t t0 (lexx t)).
apply/(measure_almost_everywhere_on_implication _ _ _).
apply: (measure_almost_everywhere_mono LM _ ((measure_almost_everywhere_on_implication _ _ _).1 derivative))=> t data in_C t0.
have quotient := real_curve_derivative_product (real_curve_reciprocal_actual_derivative (lt0r_neq0 t0)) (data in_C).
have algebra : -((t^-1)^+2)*P t+t^-1*fine (density t)=t^-1*(fine (density t)-fine (avg t)).
  rewrite formula //; ring.
rewrite algebra in quotient.
apply: (@real_derivative_neighbourhood_agreement R (fun u => u^-1*P u) (fun u => fine (avg u)) t (t/2)) => //.
  by rewrite divr_gt0 ?ltr0n.
move=> u near; symmetry; apply: formula.
have lower := ler_norm (t-u).
rewrite distrC in lower.
have size := le_lt_trans lower near.
lra.
Qed.

End RearrangedPrimitive.
