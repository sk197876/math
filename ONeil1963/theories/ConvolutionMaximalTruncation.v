(** O'Neil (1963), Lemma 1.4(2), p. 131. Split the input at
    its rearrangement value, with the low part bounded
    pointwise and the high part controlled in L¹. The
    rectangle and excess estimates then bound the maximal
    rearrangement of the output. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic CountablyMeasurableUP
  MeasureIntegralUP MeasureIntegralComparison MeasurableFunctionUP SummableRealFunctionUP
  VectorDaniellPairingMeasurability.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageClipping.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConvolutionMaximalTruncation.
Variables (R : realType) (X Y : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Variables (g : X -> R) (h c : Y -> R).
Variables (A t u W C : R).
Local Notation excess b f := (fun x => Num.max 0 (`|f x| - b)).

Theorem oneil_1_4_maximal_convolution_truncation :
  is_measure mu -> is_measure nu -> measure_countably_measurable mu setT ->
  measure_countably_measurable nu setT ->
  (forall z, measure_measurable mu [set x | z < `|g x|]) ->
  (forall z, measure_measurable nu [set y | z < `|h y|]) ->
  0 <= A -> 0 < t -> 0 <= u -> oneil_1_2_rearrangement mu g t = u%:E ->
  is_measure_integral mu (real_total_integrand (excess u g)) W%:E ->
  (forall y, 0 <= h y /\ 0 <= c y /\ h y <= A*u+c y) ->
  is_measure_integral nu (real_total_integrand c) C%:E -> C <= A*W ->
  is_measure_measurable_function nu (real_total_integrand (excess (A*u) h)) ->
  (oneil_1_2_rearranged_average nu h t <= A%:E*oneil_1_2_rearranged_average mu g t)%E.
Proof.
move=> measure_mu measure_nu count_mu count_nu measured_g measured_h A0 t0 u0 quantile
  integral_W point integral_C cap_C measured_h_excess.
have dominated y : `|excess (A*u) h y| <= c y.
  have [h0 [c0 cap]] := point y.
  have excess0 : 0 <= excess (A*u) h y by rewrite le_max lexx.
  by rewrite (ger0_norm excess0) (ger0_norm h0) ge_max c0 /= lerBlDr addrC.
have [v [integral_v bound_v]] := @real_total_dominated_integral R Y nu measure_nu _ c C
  measured_h_excess integral_C dominated.
have upper := @oneil_1_4_rearranged_average_excess_upper R Y nu h t (A*u) v%:E measure_nu count_nu
  measured_h t0 (mulr_ge0 A0 u0) integral_v.
have exact_g := @oneil_1_4_rearranged_average_clipping R X mu g t u W%:E measure_mu count_mu
  measured_g t0 u0 quantile integral_W.
have v_cap : v <= A*W := le_trans (ler_norm v) (le_trans bound_v cap_C).
have cap : (t%:E*oneil_1_2_rearranged_average nu h t <= t%:E*(A%:E*oneil_1_2_rearranged_average mu g t))%E.
  apply: le_trans upper _.
  rewrite (muleCA t%:E) exact_g -!EFinD -EFinM lee_fin.
  have eq : A*(t*u+W) = t*(A*u)+A*W by ring.
  by rewrite eq lerD2l.
have finite_t : t%:E \is a fin_num by [].
have positive_t : (0 < t%:E)%E by rewrite lte_fin.
by rewrite (lee_pmul2l finite_t positive_t) in cap.
Qed.

End ConvolutionMaximalTruncation.
