(** O'Neil (1963), Theorem 2.6. For a bounded nonnegative Borel
    input supported on a set of finite measure, the actual
    order-one convolution has the indicated finite square integral
    when the principal output exponent is two. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology pseudometric_normed_Zmodule num_normedtype normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm EuclideanLebesgueDimensions
  EuclideanBallVolume RealMetricBackground RealPower BorelFunctionUP BorelFunctionBasic BorelRegularMeasureUP
  EssentialKernelRadialPowerIntegral ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureConullZeroIntegral MeasureSubsetIntegral MeasurableFunctionUP LebesgueScalarMeasure
  PartialFunctionUP PartialFunctionBasic PartialFunctionPreimages SummableRealFunctionUP RealTotalCharacteristicBounds
  VectorDaniellPairingMeasurability.
From ONeil1963 Require Import DistributionRearrangement RearrangedAverage RearrangedAverageClipping
  EuclideanConvolutionMeasuredSections EuclideanConvolutionTailSections EuclideanConvolutionBorel
  EuclideanOrderOneKernelBorel EuclideanOrderOneFiniteSections EuclideanKernelRearrangement
  OrderOneConvolutionFromTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanOrderOneStrongConvolution.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation Y := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation d := (1-m%:R : R).
Local Notation g := (fun x : E => (real_power (N x) d : Y)).
Local Notation near := (@essential_kernel_ball_power_integrand R m d 1).
Local Notation far := (fun x : E => g x-near x).
Local Notation avg f := (@oneil_1_2_rearranged_average R E Leb f).
Local Notation int f := (real_total_integrand f).
Local Notation power f p := (fun x => real_power `|f x| p).
Local Notation levels f := (forall r, measure_measurable Leb [set x | r < `|f x|]).
Local Notation real_measured f :=
  (is_measure_measurable_function Leb (partial_function_total (f : E -> Y))).
Local Notation excess c f := (fun x => (Num.max 0 (`|f x| - c) : Y)).
Local Notation clip c f := (fun x => (Num.min c (f x) : Y)).
Local Notation q := ((m%:R-1)/(m%:R) : R).
Local Notation K := (real_power (euclidean_unit_ball_volume R m) q*(1-q)^-1).
Variables (f : E -> Y) (D : set E) (p : R).
Local Notation cap A := (real_power 2 p*(real_power K p*(real_power (p/(p-1)) p*A))).
Local Notation convolution z x w :=
  (is_measure_integral Leb (int (fun y : E => z y*g (x-y))) w%:E).

Theorem oneil_2_6_actual_order_one_strong_convolution (M L1 A : R) :
  (2 < m)%N -> 1 < p -> p < 2 -> p^-1 = 1/2+(m%:R)^-1 ->
  is_borel_function f -> (forall y, 0 <= f y <= M) ->
  (Leb D < +oo)%E -> (forall y, ~ D y -> f y = 0) ->
  is_measure_integral Leb (int f) L1%:E ->
  is_measure_integral Leb (int (power f p)) A%:E ->
  exists (h : E -> R) (v : R), real_measured h /\
    (forall x, convolution f x (h x)) /\
    is_measure_integral Leb (int (power h 2)) v%:E /\
    0 <= v /\ v <= real_power (real_power ((p/2)*cap A) p^-1) (2-p) * cap A.
Proof.
move=> dim p1 p2 exp borel_f f_bounds finite_D zero_f L1_f input.
have dim1 : (1 < m)%N := ltn_trans (ltnSn 1) dim.
have f0 y := (andP (f_bounds y)).1.
have f_cap y := (andP (f_bounds y)).2.
have M0 : 0 <= M := le_trans (f0 0) (f_cap 0).
have d_eq : (d:R) = -(m%:R-1) by rewrite opprB.
have borel_g := @oneil_2_6_order_one_kernel_borel R m.
have [borel_near borel_far] := @oneil_2_6_order_one_kernel_parts_borel R m 1.
have g0 y : 0 <= g y := real_power_nonnegative _ _.
have in_real (z : E -> Y) (borel_z : is_borel_function z) : real_measured z.
  constructor.
  - by rewrite partial_function_total_domain; exact: measure_almost_everywhere_true LM.
  move=> U U_open; rewrite partial_function_total_preimage.
  exact: (borel_regular_borel_measurable LM (euclidean_lebesgue_borel_regular R m) (borel_z U U_open)).
have levels_f := @oneil_1_6_convolution_measurable_levels R m f (in_real f borel_f).
have levels_g := @oneil_1_6_convolution_measurable_levels R m g (in_real g borel_g).
have finite_distribution c (c0 : 0 < c) : (oneil_1_2_distribution Leb f c < +oo)%E.
  apply: le_lt_trans _ finite_D.
  apply: (measure_mono LM)=> y high.
  apply: contrapT=> off.
  by move: high; rewrite /mkset (zero_f y off) normr0 ltNge ltW.
have excess_zero : is_measure_integral Leb (int (excess M f)) 0%E.
  apply: (@measure_almost_zero_integral R E Leb LM).
  apply: (measure_almost_everywhere_mono LM _ (measure_almost_everywhere_true LM))=> y _.
  change (partial_function_graph (int (excess M f)) y 0%E).
  have nonpos : f y - M <= 0 by rewrite subr_le0; exact: f_cap.
  by rewrite real_total_integrand_graph (ger0_norm (f0 y)) (max_idPl nonpos).
have finite_f t (t0 : 0 < t) : (avg f t < +oo)%E.
  have estimate := @oneil_1_4_rearranged_average_excess_upper R E Leb f t M 0%E LM
    (euclidean_lebesgue_countably_measurable R m) levels_f t0 M0 excess_zero.
  rewrite adde0 EFinM in estimate.
  have upper : (avg f t <= M%:E)%E.
    by move: estimate; rewrite lee_pmul2l // lte_fin.
  exact: le_lt_trans upper (ltry _).
have finite_g t (t0 : 0 < t) : (avg g t < +oo)%E.
  by rewrite d_eq oneil_2_6_order_one_kernel_rearranged_average // ltry.
have finite_values (z : E -> Y) w (z_bounds : forall y, 0 <= z y <= M)
    (borel_z : is_borel_function z) (integral_z : is_measure_integral Leb (int z) w%:E) :
    exists h : E -> R, real_measured h /\ forall x, convolution z x (h x).
  have near_z x := @oneil_1_3_borel_convolution_section R m z near x borel_z borel_near.
  have far_z x := @oneil_1_3_borel_convolution_section R m z far x borel_z borel_far.
  have sections := @oneil_2_6_order_one_finite_sections R m z M w dim1 z_bounds integral_z near_z far_z.
  exact: (@oneil_1_3_measurable_finite_convolution R m z g (fun y => (andP (z_bounds y)).1) g0
    (@oneil_1_3_borel_convolution_joint R m z g borel_z borel_g) sections).
have [h [measured_h full]] := finite_values f L1 f_bounds borel_f L1_f.
have excess_borel (z : E -> Y) c : is_borel_function z -> is_borel_function (excess c z).
  move=> borel_z.
  have cont : continuous (fun u : Y => (Num.max 0 (`|u| - c) : Y)).
    change (continuous (fun u : R^o => (Num.max 0 (`|u| - c) : R^o))).
    move=> u; apply: (@continuous_max R R^o (fun _ => 0) (fun y => `|y| - c) u); first exact: cvg_cst.
    apply: cvgB; last exact: cvg_cst.
    exact: (@norm_continuous R R^o u).
  exact: (borel_function_composition borel_z (continuous_borel_function cont)).
have clipped_parts a (a0 : 0 <= a) :
    exists low high : E -> R, real_measured high /\
      forall x, convolution (clip a f) x (low x) /\ convolution (excess a f) x (high x).
  have clip_cont : continuous (fun u : Y => (Num.min a u : Y)).
    by move=> y; apply: continuous_min; [exact: cvg_cst|exact: cvg_id].
  have borel_clip := borel_function_composition borel_f (continuous_borel_function clip_cont).
  have borel_high := excess_borel f a borel_f.
  have clip_bound y : 0 <= clip a f y <= f y.
    by apply/andP; split; [rewrite le_min a0 f0|rewrite ge_min lexx orbT].
  have high_bound y : 0 <= excess a f y <= f y.
    rewrite /mkset (ger0_norm (f0 y)).
    by apply/andP; split; [rewrite le_max lexx|rewrite ge_max f0 lerBlDr lerDl].
  have finite_cut (z : E -> Y) (borel_z : is_borel_function z) (bound_z : forall y, 0 <= z y <= f y) :
      exists h : E -> R, real_measured h /\ forall x, convolution z x (h x).
    have compare y : `|z y| <= f y by rewrite (ger0_norm (andP (bound_z y)).1); exact: (andP (bound_z y)).2.
    have [w [int_z _]] := @real_total_dominated_integral R E Leb LM z f L1
      (@oneil_1_3_borel_real_integrand R m z borel_z) L1_f compare.
    have z_bounds y : 0 <= z y <= M.
      by apply/andP; split; [exact: (andP (bound_z y)).1|exact: le_trans (andP (bound_z y)).2 (f_cap y)].
    exact: finite_values z w z_bounds borel_z int_z.
  have [low [_ low_values]] := finite_cut (clip a f) borel_clip clip_bound.
  have [high [high_measured high_values]] := finite_cut (excess a f) borel_high high_bound.
  by exists low,high; split=> // x; split.
have levels_h := @oneil_1_6_convolution_measurable_levels R m h measured_h.
pose kernel := (fun x : E => real_power (N x) (-(m%:R-1))).
have same_kernel : kernel = g by rewrite /kernel -d_eq.
have kernel_levels : levels kernel by rewrite same_kernel.
have tail_bound t w (t0 : 0 < t) :
    is_measure_subset_integral (@lebesgue_scalar_measure R) [set s : R | t < s]
      (int (fun s => fine (avg f s)*fine (avg kernel s))) w%:E ->
    (avg h t <= w%:E)%E.
  rewrite same_kernel=> tail.
  apply: (@oneil_1_6_euclidean_convolution_from_sections R m f g h t w t0 (finite_f t t0) (finite_g t t0)
    f0 g0 (in_real f borel_f) (in_real g borel_g) measured_h finite_distribution full clipped_parts).
  - move=> a b _ _.
    exact: (@oneil_1_3_borel_convolution_joint R m (excess a f) (excess b g)
      (excess_borel f a borel_f) (excess_borel g b borel_g)).
  exact: tail.
have [v [integral [v0 cap_v]]] := @oneil_2_6_order_one_ltwo_from_tail R m f h p 1 A
  dim p1 p2 exp levels_f kernel_levels levels_h ltr01 (finite_f 1 ltr01) input tail_bound.
by exists h,v; split=> //; split=> //; split=> //; split.
Qed.

End EuclideanOrderOneStrongConvolution.
