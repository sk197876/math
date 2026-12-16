(** O'Neil (1963), proof of Lemma 1.5, p. 132. The maximal
    rearrangement of the sum of two convolution outputs is
    bounded by the sum of their maximal rearrangements. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import MeasureUP MeasureBasic CountablyMeasurableUP
  MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  VectorDaniellPairingMeasurability.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageClipping.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionMaximalSubadditivity.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Variables (f g h : X -> R) (t a b A B : R).
Local Notation star f := (oneil_1_2_rearrangement mu f t).
Local Notation avg f := (oneil_1_2_rearranged_average mu f t).
Local Notation measured f := (forall y, measure_measurable mu [set x | y < `|f x|]).
Local Notation excess c f := (fun x => Num.max 0 (`|f x| - c)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem oneil_1_5_maximal_rearrangement_add_bound :
  is_measure mu -> measure_countably_measurable mu setT ->
  0 < t -> 0 <= a -> 0 <= b -> measured f -> measured g -> measured h ->
  star f = a%:E -> star g = b%:E -> Int (excess a f) A -> Int (excess b g) B ->
  is_measure_measurable_function mu (real_total_integrand (excess (a+b) h)) ->
  (forall x, `|h x| <= `|f x| + `|g x|) -> (avg h <= avg f+avg g)%E.
Proof.
move=> measure_mu count_mu t0 a0 b0 measured_f measured_g measured_h quantile_f quantile_g
  integral_f integral_g measurable_h dominated.
pose sum x := excess a f x+excess b g x.
have integral_sum := @real_total_integral_add R X mu measure_mu _ _ A B integral_f integral_g.
have nonneg (c : R) (v : X -> R) x : 0 <= excess c v x by rewrite le_max lexx.
have bound x : `|excess (a+b) h x| <= sum x.
  rewrite (ger0_norm (nonneg _ _ _)) ge_max /sum.
  apply/andP; split; first exact: addr_ge0 (nonneg _ _ _) (nonneg _ _ _).
  have d : `|h x| - (a+b) <= (`|f x| - a)+(`|g x| - b).
    have same : (`|f x| - a)+(`|g x| - b) = (`|f x| + `|g x|) - (a+b) by ring.
    by rewrite same lerD2r; exact: dominated.
  have f_cap : `|f x| - a <= excess a f x by rewrite le_max lexx orbT.
  have g_cap : `|g x| - b <= excess b g x by rewrite le_max lexx orbT.
  exact: le_trans d (lerD f_cap g_cap).
have [D [integral_h D_le]] := @real_total_dominated_integral R X mu measure_mu _ sum (A+B)
  measurable_h integral_sum bound.
have D_cap := le_trans (ler_norm D) D_le.
have H := @oneil_1_4_rearranged_average_excess_upper R X mu h t (a+b) D%:E measure_mu count_mu
  measured_h t0 (addr_ge0 a0 b0) integral_h.
have F := @oneil_1_4_rearranged_average_clipping R X mu f t a A%:E measure_mu count_mu
  measured_f t0 a0 quantile_f integral_f.
have G := @oneil_1_4_rearranged_average_clipping R X mu g t b B%:E measure_mu count_mu
  measured_g t0 b0 quantile_g integral_g.
have avg0 v : (0 <= avg v)%E.
  exact: (le_trans (@oneil_1_2_rearrangement_nonnegative R X mu v t)
    (@oneil_1_2_rearrangement_below_average R X mu v t t0)).
have sum_inequality : (t%:E*avg h <= t%:E*(avg f+avg g))%E.
  apply: le_trans H _.
  rewrite (ge0_muleDr _ (avg0 f) (avg0 g)) F G -!EFinD lee_fin.
  have equality : t*a+A+(t*b+B) = t*(a+b)+(A+B) by ring.
  by rewrite equality lerD2l.
have finite_t : t%:E \is a fin_num by [].
have positive_t : (0 < t%:E)%E by rewrite lte_fin.
by rewrite (lee_pmul2l finite_t positive_t) in sum_inequality.
Qed.

End ConvolutionMaximalSubadditivity.
