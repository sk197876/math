(** O'Neil (1963), Theorem 2.6. For principal output exponent
    two, combine Corollary 1.6 with Hardy's inequality and
    the secondary-exponent estimate to bound the actual output
    power integral. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology set_interval ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanBallVolume ExtendedRealOrderTopology RealPower RealPowerDivision
  RealMetricBackground RealNormUP NormMetric MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureIntegralGraphEquivalence MeasureUpperIntegralNonnegative
  MeasureConullZeroIntegral MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialExtendedOrderLoci MeasurableFunctionUP SummableRealFunctionUP
  TotalScalarLpUP TotalScalarCutoff LebesgueScalarMeasure BorelRegularMeasureUP CovariantMeasureOpenMeasurability.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageMonotone
  RearrangedPrimitive RearrangedAverageMeasurable RearrangedAveragePower RearrangedAveragePowerTransfer
  PositiveProfileMeasurability LorentzSecondaryExponent OrderOneHardyConvolution OrderOneConvolutionTailFinite
  EuclideanKernelRearrangement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrderOneConvolutionFromTail.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation ML := (@lebesgue_scalar_is_measure R).
Local Notation P := [set t : R | 0 < t].
Local Notation kernel := (fun x : E => real_power (inner_norm IP x) (-(m%:R-1))).
Local Notation avg f := (@oneil_1_2_rearranged_average R E Leb f).
Local Notation levels f := (forall d, measure_measurable Leb [set x | d < `|f x|]).
Local Notation C f t :=
  ((f : real_line_metric R -> real_line_metric R) @ (t : real_line_metric R) --> f t).
Local Notation int f := (real_total_integrand f).
Local Notation cut := (total_scalar_cutoff P).
Local Notation q := ((m%:R-1)/(m%:R) : R).
Local Notation K := (real_power (euclidean_unit_ball_volume R m) q*(1-q)^-1).
Variables (f h : E -> R) (p : R).
Local Notation cap A := (real_power 2 p*(real_power K p*(real_power (p/(p-1)) p*A))).
Local Notation F := (fun t => fine (avg f t)).
Local Notation G := (fun t => fine (avg kernel t)).
Local Notation H := (fun t => fine (avg h t)).
Local Notation product := (fun t => F t*G t).
Local Notation power f r := (fun t => real_power (f t) r).
Local Notation wpow f k r := (fun t => real_power t k * real_power (f t) r).

Theorem oneil_2_6_order_one_ltwo_from_tail (a A : R) :
  (2 < m)%N -> 1 < p -> p < 2 -> p^-1 = 1/2+(m%:R)^-1 ->
  levels f -> levels kernel -> levels h -> 0 < a -> (avg f a < +oo)%E ->
  is_measure_integral Leb (int (fun x => real_power `|f x| p)) A%:E ->
  (forall t w : R, 0 < t -> is_measure_subset_integral L [set s : R | t < s] (int product) w%:E ->
    (avg h t <= w%:E)%E) ->
  exists v : R, is_measure_integral Leb (int (fun x => real_power `|h x| 2)) v%:E /\
    0 <= v /\ v <= real_power (real_power ((p/2)*cap A) p^-1) (2-p) * cap A.
Proof.
move=> m2 p1 p2 exponent levels_f levels_g levels_h a0 finite_f original tail_h.
have m1 : (1 < m)%N := ltn_trans (ltnSn 1) m2.
have m0 : 0 < (m%:R:R) by rewrite ltr0n; exact: ltn_trans (ltnSn 0) m1.
have d0 : 0 < (m%:R-1:R) by rewrite subr_gt0 ltr1n.
have p0 := lt_trans ltr01 p1.
have two0 := ltr0n R 2.
have denominator : ((m%:R/(m%:R-1))^-1 : R) = q.
  by field; rewrite ?(gt_eqF m0) ?(gt_eqF d0).
have gap : (1-q:R) = (m%:R)^-1 by field; rewrite ?(gt_eqF m0).
have kernel_value t (t0 : 0 < t) : avg kernel t = (K*real_power t (-q))%:E.
  by rewrite oneil_2_6_order_one_kernel_rearranged_average // denominator.
have K0 : 0 <= K by rewrite gap invrK; exact: mulr_ge0 (real_power_nonnegative _ _) (ltW m0).
have G_le t (t0 : 0 < t) : G t <= K*real_power t ((m%:R)^-1-1).
  have exponent_eq : -(q:R) = (m%:R)^-1-1 by field; rewrite ?(gt_eqF m0).
  by rewrite kernel_value // exponent_eq.
have avg_nonnegative (v : E -> R) t : 0 <= fine (avg v t).
  case: (ltP 0 t)=> pos.
  - apply: fine_ge0; exact: le_trans (@oneil_1_2_rearrangement_nonnegative R E Leb v t)
      (@oneil_1_2_rearrangement_below_average R E Leb v t pos).
  pose S := [set u : R | u \in `]0,t[].
  pose integrand := partial_function_total (fun u : R =>
    (@oneil_1_2_rearrangement R E Leb v u : extended_real_line R)).
  pose restricted := partial_function_zero_extension (0 : extended_real_line R) S integrand.
  have zero : is_measure_integral L restricted 0%E.
    apply: (@measure_almost_zero_integral R R L ML).
    apply: (measure_almost_everywhere_mono ML _ (measure_almost_everywhere_true ML))=> u _.
    have outside : ~ S u.
      rewrite /S /mkset in_itv /= => /andP[u0 ut].
      by move: (lt_le_trans u0 (le_trans (ltW ut) pos)); rewrite ltxx.
    change (partial_function_graph restricted u 0%E).
    exact: (partial_function_zero_extension_off _ _ _ outside).2 erefl.
  rewrite /oneil_1_2_rearranged_average /measure_subset_upper_integral.
  change (is_true (0 <= fine ((t^-1)%:E*measure_upper_integral L restricted)%E)).
  by rewrite (measure_upper_integral_unique (measure_upper_integral_specification _ _) zero.2.1) mule0 fine0.
have [form_f _] := @oneil_1_2_finite_average_and_density R E Leb f a LM levels_f a0 finite_f.
have antitone (v : E -> R) (v_levels : levels v) (finite : forall t, 0 < t -> avg v t \is a fin_num) :
    forall t u, 0 < t -> t <= u -> fine (avg v u) <= fine (avg v t).
  move=> t u t0 tu.
  have compare := @oneil_1_2_rearranged_average_antitone R E Leb v t u LM v_levels t0 tu.
  by rewrite -(fineK (finite t t0)) -(fineK (finite u (lt_le_trans t0 tu))) lee_fin in compare.
have F_cont := @oneil_1_6_rearranged_average_continuous_positive R E Leb f a LM levels_f a0 finite_f.
have finite_g : (avg kernel a < +oo)%E by rewrite kernel_value // ltry.
have G_cont := @oneil_1_6_rearranged_average_continuous_positive R E Leb kernel a LM levels_g a0 finite_g.
have [E_f [norm_f [E_f0 E_f_bound]]] := @oneil_2_2_decreasing_average_power_integral R E Leb f p a A
  LM (euclidean_lebesgue_countably_measurable R m) levels_f p1 a0 finite_f original.
have energy : is_measure_integral L (int (cut (power F p))) E_f%:E.
  apply: (measure_integral_graph_equivalent _ norm_f)=> t z.
  exact: (total_scalar_cutoff_integrand_graph P (power F p) t z).
have comparison t (t0 : 0 < t) : exists w : R, is_measure_subset_integral L [set s : R | t < s] (int product) w%:E /\
    (avg h t <= w%:E)%E.
  have [w integral] := @oneil_2_6_fractional_convolution_tail_finite R p (m%:R)^-1 K F G E_f t
    p0 exponent K0 E_f0 t0 (avg_nonnegative f) (fun u _ => avg_nonnegative kernel u)
    (antitone f levels_f form_f) F_cont G_cont G_le energy.
  by exists w; split; last exact: tail_h integral.
have finite_h : (avg h a < +oo)%E.
  have [w [_ le_w]] := comparison a a0.
  exact: (le_lt_trans le_w (ltry _)).
have [form_h _] := @oneil_1_2_finite_average_and_density R E Leb h a LM levels_h a0 finite_h.
have H_cont := @oneil_1_6_rearranged_average_continuous_positive R E Leb h a LM levels_h a0 finite_h.
have actual_tail t (t0 : 0 < t) : exists w : R,
    is_measure_subset_integral L [set s : R | t < s] (int product) w%:E /\ H t <= w.
  have [w [integral le_w]] := comparison t t0.
  exists w; split=> //.
  by rewrite -(fineK (form_h t t0)) lee_fin in le_w.
have [B [output [B0 B_bound]]] := @oneil_2_6_fractional_convolution_hardy_bound R p (m%:R)^-1 K F G H E_f
  p1 exponent K0 (fun t _ => avg_nonnegative f t) (fun t _ => avg_nonnegative kernel t)
  (fun t _ => avg_nonnegative h t) F_cont G_cont H_cont G_le energy actual_tail.
have measured_P : measure_measurable L P.
  apply: (@borel_regular_open_measurable R (real_line_metric R) L (lebesgue_scalar_borel_regular R)).
  apply: (@real_strict_upper_level_open R (real_line_metric R) (fun u => u) 0).
  by move=> u; exact: cvg_id.
pose k := (2/2-1 : R).
have measured_H := @oneil_2_6_positive_profile_weighted_power_measurable R H k 2 two0
  (fun t _ => avg_nonnegative h t) H_cont.
have measured_two := @oneil_2_6_positive_profile_measurable_integrand R P (wpow H k 2) measured_P
  (fun t Ht => Ht) measured_H.
have [J [int_H [J0 J_bound]]] := @oneil_2_5_secondary_exponent_integral R 2 p H 2 B
  two0 p0 p2 B0 (avg_nonnegative h) (antitone h levels_h form_h) output measured_two.
have no_weight : wpow H k 2 = power H 2.
  by apply: funext=> t; rewrite /k divff ?pnatr_eq0 // subrr real_power_zero_exponent mul1r.
rewrite -/k no_weight in int_H.
have [v [int_v [v0 v_le]]] := @oneil_2_6_decreasing_average_power_to_original R E Leb h 2 a J
  LM (euclidean_lebesgue_countably_measurable R m) levels_h two0 a0 finite_h int_H.
pose B_cap := cap A.
have B_le : B <= B_cap.
  apply: le_trans B_bound _.
  exact: (ler_wpM2l (real_power_nonnegative 2 p) (ler_wpM2l (real_power_nonnegative K p) E_f_bound)).
have weighted_le : (p/2)*B <= (p/2)*B_cap := ler_wpM2l (divr_ge0 (ltW p0) (ltW two0)) B_le.
have K_le := @real_power_monotone R _ _ p^-1 (mulr_ge0 (divr_ge0 (ltW p0) (ltW two0)) B0)
  weighted_le (ltac:(by rewrite invr_gt0)).
have J_le := @real_power_monotone R _ _ (2-p) (real_power_nonnegative _ _) K_le (ltac:(by rewrite subr_gt0)).
exists v; split=> //; split=> //.
apply: le_trans (le_trans v_le J_bound) _.
exact: (ler_pM (real_power_nonnegative _ _) B0 J_le B_le).
Qed.

End OrderOneConvolutionFromTail.
