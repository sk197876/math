(** Menne (2012), proof of Lemma 6.1 for principal output exponent
    two and base dimension greater than two. The segment estimate
    bounds the deviation by its order-one potential. Integrate its
    square with O'Neil's strong convolution estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  RealMetricBackground RealPower RealPowerContinuity EuclideanLebesgueDimensions EuclideanBallVolume
  BorelFunctionUP BorelRegularMeasureUP TopologicalBorel
  ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureNonnegativeLowerIntegral RestrictedIntegralIdentity MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension SummableRealFunctionUP SummableRealArithmetic
  TotalScalarCutoff RealTotalCharacteristicBounds VectorDaniellPairingMeasurability.
From ONeil1963 Require Import EuclideanConvolutionBorel EuclideanOrderOneKernelBorel EuclideanOrderOneStrongConvolution.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationStrongPotential.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Variables (U : set X) (f : X -> real_line_metric R) (v : X -> R) (c p : R).
Local Notation mu := (measure_restrict Leb U).
Local Notation q := ((m%:R-1)/(m%:R) : R).
Local Notation K := (real_power (euclidean_unit_ball_volume R m) q*(1-q)^-1).
Local Notation cap B := (real_power 2 p*(real_power K p*(real_power (p/(p-1)) p*B))).
Local Notation D x := (real_power (N x) (1-m%:R)).
Local Notation int f := (real_total_integrand f).
Local Notation power f p := (fun x => real_power `|f x| p).
Local Notation square := (fun x : X => (v x)^+2).
Local Notation cut := (total_scalar_cutoff U).

Theorem menne_6_1_strong_mean_potential (M L1 B : R) :
  (2 < m)%N -> 1 < p -> p < 2 -> p^-1 = 1/2+(m%:R)^-1 ->
  open U -> (Leb U < +oo)%E -> 0 <= c -> 0 <= M ->
  is_borel_function f -> (forall y, 0 <= f y) -> (forall y, U y -> f y <= M) ->
  (forall x, 0 <= v x) -> is_borel_function (square : X -> real_line_metric R) ->
  is_measure_integral mu (int f) L1%:E -> is_measure_integral mu (int (power f p)) B%:E ->
  (forall x w, U x -> 0 <= w ->
    is_measure_subset_integral Leb U (int (fun y : X => f y*D (y-x))) w%:E -> v x <= c*w) ->
  exists w : R, is_measure_integral mu (int square) w%:E /\
    0 <= w /\ w <= c^+2*(real_power (real_power ((p/2)*cap B) p^-1) (2-p) * cap B).
Proof.
move=> dim p1 p2 exp open_U finite_U c0 M0 borel_f f0 upper v0 borel_square integral_f integral_power potential.
have borel_U := open_borel_set open_U.
have measured_U := @borel_regular_borel_measurable R X Leb LM (euclidean_lebesgue_borel_regular R m) U borel_U.
have borel_cut := @oneil_borel_real_cutoff R X U f borel_U borel_f.
have cut_bounds y : 0 <= cut f y <= M.
  case: (pselect (U y))=> Uy.
  - by rewrite (total_scalar_cutoff_on _ Uy) f0 (upper y Uy).
  by rewrite (total_scalar_cutoff_off _ Uy) lexx.
have cut_lone : is_measure_integral Leb (int (cut f)) L1%:E.
  have local := (@restricted_integral_zero_extension_iff R X Leb LM U _ _ measured_U).1 integral_f.
  apply: (measure_integral_graph_equivalent _ local)=> x z.
  exact: (total_scalar_cutoff_integrand_graph U f x z).
have cut_power : is_measure_integral Leb (int (power (cut f) p)) B%:E.
  have local := (@restricted_integral_zero_extension_iff R X Leb LM U _ _ measured_U).1 integral_power.
  apply: (measure_integral_graph_equivalent _ local)=> x z.
  case: (pselect (U x))=> Ux.
  - by rewrite !partial_function_zero_extension_on // !real_total_integrand_graph (total_scalar_cutoff_on _ Ux).
  rewrite (partial_function_zero_extension_off _ _ _ Ux) real_total_integrand_graph (total_scalar_cutoff_off _ Ux).
  have p0 := lt_trans ltr01 p1.
  by rewrite normr0 (real_power_zero_base (lt0r_neq0 p0)); split=> eq; exact: esym eq.
have [h [J [_ [sections [int_h [J0 J_bound]]]]]] :=
  @oneil_2_6_actual_order_one_strong_convolution R m (cut f) U p M L1 B
  dim p1 p2 exp borel_cut cut_bounds finite_U (@total_scalar_cutoff_off R X U f) cut_lone cut_power.
have h0 x : 0 <= h x.
  have positive y : 0 <= cut f y*D (x-y) :=
    mulr_ge0 (andP (cut_bounds y)).1 (real_power_nonnegative _ _).
  have hlo := @measure_lower_integral_nonnegative R X Leb LM _
    (@real_total_nonnegative_almost R X Leb LM _ positive).
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) (sections x).2.2) lee_fin in hlo.
have pointwise x (Ux : U x) : v x <= c*h x.
  have actual : is_measure_subset_integral Leb U (int (fun y : X => f y*D (y-x))) (h x)%:E.
    apply: (measure_integral_graph_equivalent _ (sections x))=> y z.
    rewrite real_total_integrand_graph.
    case: (pselect (U y))=> Uy.
    - rewrite (partial_function_zero_extension_on _ _ _ Uy) real_total_integrand_graph (total_scalar_cutoff_on _ Uy).
      by rewrite -[x-y]opprB inner_normN.
    rewrite (partial_function_zero_extension_off _ _ _ Uy) (total_scalar_cutoff_off _ Uy) mul0r.
    by split=> eq; exact: esym eq.
  exact: (potential x (h x) Ux (h0 x) actual).
have borel_result := @oneil_borel_real_cutoff R X U square borel_U borel_square.
have measured_result := @oneil_1_3_borel_real_integrand R m (cut square) borel_result.
have majorant := @real_total_integral_scale R X Leb LM (power h 2) J (c^+2) int_h.
have cut0 x : 0 <= cut square x.
  case: (pselect (U x))=> Ux; last by rewrite (total_scalar_cutoff_off _ Ux).
  by rewrite (total_scalar_cutoff_on _ Ux) sqr_ge0.
have dominates x : `|cut square x| <= c^+2 * power h 2 x.
  rewrite (ger0_norm (cut0 x)).
  case: (pselect (U x))=> Ux.
  - rewrite (total_scalar_cutoff_on _ Ux) (ger0_norm (h0 x)) real_power_two // -exprMn.
    exact: (@lerXn2r R 2 _ _ (v0 x) (mulr_ge0 c0 (h0 x)) (pointwise x Ux)).
  by rewrite (total_scalar_cutoff_off _ Ux); exact: mulr_ge0 (sqr_ge0 c) (real_power_nonnegative _ _).
have [w [int_w w_le]] := @real_total_dominated_integral R X Leb LM _ _ _ measured_result majorant dominates.
have lower := @measure_lower_integral_nonnegative R X Leb LM _
  (@real_total_nonnegative_almost R X Leb LM _ cut0).
have w0 : 0 <= w.
  by rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) int_w.2.2) lee_fin in lower.
exists w; split.
  apply: (@restricted_integral_zero_extension_iff R X Leb LM U _ _ measured_U).2.
  apply: (measure_integral_graph_equivalent _ int_w)=> x z.
  exact: iff_sym (total_scalar_cutoff_integrand_graph U square x z).
split=> //.
rewrite (ger0_norm w0) in w_le.
exact: le_trans w_le (ler_wpM2l (sqr_ge0 c) J_bound).
Qed.

End InterpolationStrongPotential.
