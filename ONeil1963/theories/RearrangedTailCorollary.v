(** O'Neil (1963), Corollary 1.6, pp. 133–134.
    Convert the weighted tail in Lemma 1.5 to a Lebesgue integral,
    then integrate by parts and compare the decreasing rearrangements
    with their decreasing averages. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology MeasureUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralComparison MeasureDensity MeasureChangeOfDensity MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialExtendedOrderLoci
  PartialDensityProduct MeasurableFunctionUP MeasurableGraphEquivalence MeasurableZeroExtension SummableRealFunctionUP
  LebesgueScalarMeasure CovariantMeasureOpenMeasurability BorelRegularMeasureUP TotalScalarCutoff
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral RealTotalCharacteristicBounds.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedPositiveDensity
  RearrangedPositiveDensityLaws RearrangedPrimitive RearrangedTailIntegrability RearrangedAveragesTailIdentity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RearrangedTailCorollary.
Variables (R : realType) (X Y : choiceType) (mu : set X -> \bar R) (nu : set Y -> \bar R).
Variables (f : X -> R) (g : Y -> R) (a : R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation A := (@oneil_1_2_rearranged_average R X mu f).
Local Notation B := (@oneil_1_2_rearranged_average R Y nu g).
Local Notation Df := (@oneil_1_5_positive_rearranged_density R X mu f).
Local Notation Dg := (@oneil_1_5_positive_rearranged_density R Y nu g).
Local Notation SF := (@oneil_1_2_rearrangement R X mu f).
Local Notation F t := (fine (A t)).
Local Notation G t := (fine (B t)).
Local Notation fstar t := (fine (Df t)).
Local Notation gstar t := (fine (Dg t)).
Local Notation S := [set t : R | a < t].
Local Notation cut h := (total_scalar_cutoff S h).
Local Notation integral h w := (is_measure_integral L (real_total_integrand (cut h)) w).
Local Notation total h := (partial_function_total (fun t : R => (h t : extended_real_line R))).
Local Notation weight := (measure_with_density L (total Dg)).

Hypotheses (measure_mu : is_measure mu) (measure_nu : is_measure nu).
Hypothesis levels_f : forall v, measure_measurable mu [set x | v < `|f x|].
Hypothesis levels_g : forall v, measure_measurable nu [set y | v < `|g y|].
Hypotheses (a0 : 0 < a) (finite_A : (A a < +oo)%E) (finite_B : (B a < +oo)%E).

Lemma oneil_1_6_weighted_tail_value w :
  integral (fun t => fstar t*gstar t) w ->
  is_measure_subset_integral weight S (total SF) w.
Proof.
move=> ordinary.
have [_ f_finite] := @oneil_1_2_finite_average_and_density R X mu f a measure_mu levels_f a0 finite_A.
have [_ g_finite] := @oneil_1_2_finite_average_and_density R Y nu g a measure_nu levels_g a0 finite_B.
have measured_S : measure_measurable L S.
  apply: (@borel_regular_open_measurable R (real_line_metric R) L (lebesgue_scalar_borel_regular R)).
  apply: (@real_strict_upper_level_open R (real_line_metric R) (fun t => t) a).
  by move=> t; exact: cvg_id.
have measured_g := @oneil_1_5_positive_rearranged_density_measurable R Y nu g measure_nu levels_g.
have measured_f := @oneil_1_5_positive_rearranged_density_measurable R X mu f measure_mu levels_f.
have nonnegative := @oneil_1_5_positive_rearranged_density_nonnegative R Y nu g.
pose zero := partial_function_zero_extension (0%E : extended_real_line R) S (total SF).
have same t z : partial_function_graph (partial_function_zero_extension (0%E : extended_real_line R) S (total Df)) t z <->
    partial_function_graph zero t z.
  case: (pselect (S t))=> at_t.
  - have pos := lt_trans a0 at_t.
    rewrite /zero !partial_function_zero_extension_on //.
    change (Df t = z <-> SF t = z).
    by rewrite /oneil_1_5_positive_rearranged_density pos.
  by rewrite /zero !partial_function_zero_extension_off.
have measured_zero := @measurable_function_graph_equivalent R R _ L _ _ same
  (measurable_zero_extension LM (0%E : extended_real_line R) measured_S measured_f).
apply: (@measure_density_integral_iff R R L weight LM (total Dg) zero
  (measure_with_density_laws L (total Dg)) measured_g nonnegative measured_zero w).2.
apply: (@measure_integral_graph_equivalent R R L _ _ w _ ordinary)=> t z.
rewrite real_total_integrand_graph.
case: (pselect (S t))=> at_t.
  have pos := lt_trans a0 at_t.
  have Df_eq : Df t = SF t by rewrite /oneil_1_5_positive_rearranged_density pos.
  have f_value u : partial_function_graph zero t u <-> (fstar t)%:E = u.
    rewrite /zero partial_function_zero_extension_on //.
    change (SF t = u <-> (fstar t)%:E = u).
    by rewrite fineK // Df_eq.
  have g_value v : partial_function_graph (total Dg) t v <-> (gstar t)%:E = v.
    change (Dg t = v <-> (gstar t)%:E = v).
    by rewrite fineK.
  rewrite (total_scalar_cutoff_on _ at_t) EFinM.
  split.
  - move=> eq; apply/partial_density_product_graph; exists (fstar t)%:E,(gstar t)%:E.
    by split; [apply/f_value|split; [apply/g_value|]].
  move/partial_density_product_graph=> [u [v [/f_value <- [/g_value <- eq]]]].
  exact eq.
have f_zero u : partial_function_graph zero t u <-> u = 0%E.
  by rewrite /zero partial_function_zero_extension_off.
rewrite (total_scalar_cutoff_off _ at_t); split.
- move=> <-; apply/partial_density_product_graph; exists 0%E,(Dg t).
  by split; [apply/f_zero|split; [|rewrite mul0e]].
by move/partial_density_product_graph=> [u [v [/f_zero -> [_ <-]]]]; rewrite mul0e.
Qed.

Theorem oneil_1_6_bound_by_product_of_decreasing_averages (H M : \bar R) :
  integral (fun t => F t*G t) M ->
  (forall w : R, (0 <= w)%R ->
    is_measure_subset_integral weight S (total SF) w%:E ->
    (H <= a%:E*A a*B a+w%:E)%E) ->
  (H <= M)%E.
Proof.
move=> integral_M from_1_5.
case: (eqVneq M +oo%E)=> [->|finite].
  exact: leey.
have [f_finite f_density] := @oneil_1_2_finite_average_and_density R X mu f a measure_mu levels_f a0 finite_A.
have [g_finite g_density] := @oneil_1_2_finite_average_and_density R Y nu g a measure_nu levels_g a0 finite_B.
have f_bounds t (t0 : 0 < t) : 0 <= fstar t <= F t.
  have order := @oneil_1_2_rearrangement_below_average R X mu f t t0.
  have eq : Df t = SF t by rewrite /oneil_1_5_positive_rearranged_density t0.
  apply/andP; split.
  - by apply: fine_ge0; rewrite eq; exact: oneil_1_2_rearrangement_nonnegative.
  rewrite -eq in order.
  exact: fine_le (f_density t) (f_finite t t0) order.
have g_bounds t (t0 : 0 < t) : 0 <= gstar t <= G t.
  have order := @oneil_1_2_rearrangement_below_average R Y nu g t t0.
  have eq : Dg t = @oneil_1_2_rearrangement R Y nu g t by rewrite /oneil_1_5_positive_rearranged_density t0.
  apply/andP; split.
  - by apply: fine_ge0; rewrite eq; exact: oneil_1_2_rearrangement_nonnegative.
  rewrite -eq in order.
  exact: fine_le (g_density t) (g_finite t t0) order.
have integral_nonnegative h w : integral h w -> (forall t, 0 <= cut h t) -> (0 <= w)%E.
  move=> value nonnegative.
  have hlo := @measure_lower_integral_nonnegative R R L LM _
    (@real_total_nonnegative_almost R R L LM _ nonnegative).
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) value.2.2) in hlo.
have product0 t : 0 <= cut (fun u => F u*G u) t.
  case: (pselect (S t))=> at_t; last by rewrite (total_scalar_cutoff_off _ at_t).
  have [f0 f_le] := andP (f_bounds t (lt_trans a0 at_t)).
  have [g0 g_le] := andP (g_bounds t (lt_trans a0 at_t)).
  by rewrite (total_scalar_cutoff_on _ at_t); exact: mulr_ge0 (le_trans f0 f_le) (le_trans g0 g_le).
have M0 := integral_nonnegative _ _ integral_M product0.
have Mfin : M \is a fin_num.
  by rewrite ge0_fin_numE // lt_neqAle finite leey.
have product : is_measure_summable L (real_total_integrand (cut (fun t => F t*G t))).
  exists (fine M); by rewrite fineK.
have [[w integral_w] [[i integral_i] [j integral_j]]] :=
  @oneil_1_6_summable_rearranged_tail_products R X Y mu nu f g a
    measure_mu measure_nu levels_f levels_g a0 finite_A finite_B product.
have monotone (h k : R -> R) u v : integral h u -> integral k v ->
    (forall t, S t -> h t <= k t) -> (u <= v)%E.
  move=> integral_u integral_v order.
  apply: (@measure_integral_monotone R R L LM _ _ _ _ integral_u integral_v).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> t _.
  exists (cut h t)%:E,(cut k t)%:E; rewrite !real_total_integrand_graph lee_fin.
  split=> //; split=> //.
  case: (pselect (S t))=> at_t.
  - by rewrite !(total_scalar_cutoff_on _ at_t); exact: order t at_t.
  by rewrite !(total_scalar_cutoff_off _ at_t).
have w0 : 0 <= w.
  have nonneg t : 0 <= cut (fun u => fstar u*gstar u) t.
    case: (pselect (S t))=> at_t; last by rewrite (total_scalar_cutoff_off _ at_t).
    have [f0 _] := andP (f_bounds t (lt_trans a0 at_t)).
    have [g0 _] := andP (g_bounds t (lt_trans a0 at_t)).
    by rewrite (total_scalar_cutoff_on _ at_t); exact: mulr_ge0 f0 g0.
  by have bound := integral_nonnegative _ _ integral_w nonneg; rewrite lee_fin in bound.
have w_i : w <= i.
  rewrite -lee_fin; apply: (monotone _ _ _ _ integral_w integral_i)=> t at_t.
  have [_ f_le] := andP (f_bounds t (lt_trans a0 at_t)).
  have [g0 _] := andP (g_bounds t (lt_trans a0 at_t)).
  exact (@ler_wpM2r R (gstar t) g0 _ _ f_le).
have j_M : (j%:E <= M)%E.
  apply: (monotone _ _ _ _ integral_j integral_M)=> t at_t.
  have [f0 _] := andP (f_bounds t (lt_trans a0 at_t)).
  have [g0 g_le] := andP (g_bounds t (lt_trans a0 at_t)).
  by apply: (@ler_wpM2r R (G t) (le_trans g0 g_le)); rewrite lerBlDr lerDl.
have identity := @oneil_1_6_rearranged_averages_tail_identity R X Y mu nu f g a i j
  measure_mu measure_nu levels_f levels_g a0 finite_A finite_B product integral_i integral_j.
apply: le_trans _ j_M.
apply: le_trans (from_1_5 w w0 (oneil_1_6_weighted_tail_value integral_w)) _.
rewrite -(fineK (f_finite a a0)) -(fineK (g_finite a a0)) -!EFinM -EFinD lee_fin -identity.
by rewrite -[a*F a*G a]mulrA lerD2l.
Qed.

End RearrangedTailCorollary.
