(** O'Neil (1963), Theorem 2.6. For a bounded integrable
    nonnegative input, the order-one convolution has an actual
    finite integral at each centre. Split only the kernel at a
    fixed positive radius to justify existence of the sections. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm
  EuclideanLebesgueTranslation EuclideanBallVolume EssentialKernelRadialPowerIntegral RealPower
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureBijectionIntegralTransport PartialFunctionUP MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  VectorDaniellPairingMeasurability.
From ONeil1963 Require Import EuclideanKernelTruncation EuclideanConvolutionFar.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanOrderOneFiniteSections.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation near := (@essential_kernel_ball_power_integrand R m (1-m%:R) 1).
Local Notation kernel x := (real_power (N x) (1-m%:R)).
Local Notation far x := (kernel x-near x).
Variables (f : E -> R).
Local Notation integrand f := (real_total_integrand f).
Local Notation measured f := (is_measure_measurable_function Leb (integrand f)).
Local Notation int f w := (is_measure_integral Leb (integrand f) w%:E).

Theorem oneil_2_6_order_one_finite_sections (M A : R) :
  (1 < m)%N -> (forall y, 0 <= f y <= M) -> int f A ->
  (forall x, measured (fun y : E => f y*near (x-y))) ->
  (forall x, measured (fun y : E => f y*far (x-y))) ->
  forall x, exists b : R, int (fun y : E => f y*kernel (x-y)) b.
Proof.
move=> dim f_bounds input measured_near measured_far x.
have dim0 : (0 < m)%N := ltn_trans (ltnSn 0) dim.
have f0 y := (andP (f_bounds y)).1.
have f_cap y := (andP (f_bounds y)).2.
pose C := m%:R*euclidean_unit_ball_volume R m.
have centered : int near C.
  by move: (@oneil_2_6_order_one_kernel_near_integral R m 1 dim0 ltr01); rewrite mulr1.
have translated := (measure_bijection_integral_iff LM
    (@euclidean_lebesgue_translation_bijection R m (-x)) _ _).2 centered.
have shifted : int (fun y : E => near (x-y)) C.
  apply: (measure_integral_graph_equivalent _ translated)=> y w.
  change (partial_function_graph (integrand near) (-x+y) w <->
    partial_function_graph (integrand (fun z : E => near (x-z))) y w).
  rewrite !real_total_integrand_graph.
  have equal : near (-x+y) = near (x-y).
    by rewrite /essential_kernel_ball_power_integrand [-x+y]addrC -opprB inner_normN.
  by rewrite equal.
have majorant := @real_total_integral_scale R E Leb LM (fun y : E => near (x-y)) C M shifted.
have near0 y : 0 <= near (x-y).
  by rewrite /essential_kernel_ball_power_integrand; case: ifP=> _; [exact: real_power_nonnegative|exact: lexx].
have dominates y : `|f y*near (x-y)| <= M*near (x-y).
  by rewrite (ger0_norm (mulr_ge0 (f0 y) (near0 y))); exact: (@ler_wpM2r R _ (near0 y) _ _ (f_cap y)).
have [u [int_near _]] := @real_total_dominated_integral R E Leb LM _ _ _ (measured_near x) majorant dominates.
have restriction : measure_restrict Leb setT = Leb.
  by apply: funext=> B; rewrite /measure_restrict setTI.
have outer := @oneil_2_6_outer_convolution_bound R m setT f 1 A x dim ltr01 f0.
rewrite restriction in outer.
have [v [int_far _]] := outer input (measured_far x).
have sum := @real_total_integral_add R E Leb LM _ _ u v int_near int_far.
exists (u+v); apply: (measure_integral_graph_equivalent _ sum)=> y w.
rewrite !real_total_integrand_graph.
by have -> : f y*near (x-y)+f y*far (x-y)=f y*kernel (x-y) by ring.
Qed.

End EuclideanOrderOneFiniteSections.
