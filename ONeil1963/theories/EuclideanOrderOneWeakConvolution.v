(** O'Neil (1963), Lemma 1.4 and Theorem 2.6. Use the actual
    inner and outer convolution integrals to obtain the weak
    order-one estimate on a finite-measure domain. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric InnerNorm
  EuclideanBallVolume EssentialKernelRadialPowerIntegral RealPower MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralBounds MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  RealTotalCharacteristicBounds ProductMeasure PartialFunctionUP PartialProductSections ParameterizedIntegral.
From ONeil1963 Require Import DistributionRearrangement EuclideanConvolutionNear EuclideanConvolutionFar
  ConvolutionRealRepresentative ConvolutionTruncationWeakBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanOrderOneWeakConvolution.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space IP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation kernel x := (real_power (inner_norm IP x) (1-m%:R)).
Local Notation near r := (@essential_kernel_ball_power_integrand R m (1-m%:R) r).
Local Notation K := (m%:R*euclidean_unit_ball_volume R m).
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Local Notation nu := (product_measure measure_mu measure_mu).
Variable f : E -> R.
Local Notation inner_product r := (real_total_integrand (fun p : E*E => f p.2*near r (p.1-p.2))).
Local Notation inside r x := (fun y : E => f y*near r (x-y)).
Local Notation outside r x := (fun y : E => f y*(kernel (x-y)-near r (x-y))).
Local Notation convolution x u := (is_measure_integral mu
  (real_total_integrand (fun y : E => f y*kernel (x-y))) u%:E).

Theorem oneil_2_6_actual_order_one_weak_convolution (M : R) :
  (1 < m)%N -> 0 < M -> (forall y, 0 <= f y) ->
  measure_measurable Leb U -> (Leb U < +oo)%E ->
  is_measure_integral mu (real_total_integrand f) M%:E ->
  (forall r, 0 < r -> is_measure_measurable_function nu (inner_product r)) ->
  (forall r x, 0 < r -> is_measure_measurable_function mu (real_total_integrand (outside r x))) ->
  exists h : E -> R, (forall x, 0 <= h x) /\
    measure_almost_everywhere mu [set x | convolution x (h x)] /\
    forall t, 0 < t -> (oneil_1_2_distribution mu h (2*t) <=
      (K*real_power (M/t) (m%:R/(m%:R-1)))%:E)%E.
Proof.
move=> m1 M0 f0 measured_U finite_U int_f measured_inner measured_outer.
have m0 := ltn_trans (ltn0Sn 0) m1.
have K0 : 0 <= K by apply: mulr_ge0; [exact: ler0n|exact: ltW (@euclidean_unit_ball_volumeE R m).2].
have decompose r : 0 < r -> exists (a b : E -> R) (w : R),
    (forall x, 0 <= a x) /\ (forall x, 0 <= b x <= M*real_power r (1-m%:R)) /\
    is_measure_integral mu (real_total_integrand a) w%:E /\ w <= K*M*r /\
    measure_almost_everywhere mu [set x | convolution x (a x+b x)].
  move=> r0.
  pose sections := partial_product_vertical_section (inner_product r).
  pose partial := parameterized_integral mu sections.
  have [w [int_partial /andP[_ cap_near]]] := @oneil_2_6_inner_convolution_lone R m U f r M
    m0 r0 measured_U finite_U f0 int_f (measured_inner r r0).
  have near_graph x u : partial_function_graph partial x u%:E ->
      is_measure_integral mu (real_total_integrand (inside r x)) u%:E.
    move=> graph; have integral_x := (parameterized_integral_specification mu sections x u%:E).1 graph.
    by apply: (measure_integral_graph_equivalent _ integral_x)=> y v.
  have near_nonnegative x u : partial_function_graph partial x u%:E -> 0 <= u.
    move=> graph; have value := near_graph x u graph.
    rewrite -lee_fin (measure_lower_integral_unique value.2.2 (measure_lower_integral_specification mu _)).
    apply: (@measure_lower_integral_nonnegative R E mu measure_mu).
    apply: (@real_total_nonnegative_almost R E mu measure_mu (inside r x))=> y.
    apply: mulr_ge0 (f0 y) _.
    by rewrite /essential_kernel_ball_power_integrand; case: ifP=> _; [exact: real_power_nonnegative|exact: lexx].
  have [a [a0 [int_a a_graph]]] := oneil_convolution_nonnegative_real_representative measure_mu int_partial near_nonnegative.
  have outer x := @oneil_2_6_outer_convolution_bound R m U f r M x m1 r0 f0 int_f (measured_outer r x r0).
  have [b b_value] := choice outer.
  exists a,b,w; split; first exact a0.
  split; first by move=> x; exact: (b_value x).2.
  split; first exact int_a.
  split.
  - have same : K*r*M = K*M*r by ring.
    by rewrite same in cap_near.
  apply: (measure_almost_everywhere_mono measure_mu _ a_graph)=> x ax.
  have sum := @real_total_integral_add R E mu measure_mu (inside r x) (outside r x) (a x) (b x)
    (near_graph x (a x) ax) (b_value x).1.
  apply: (measure_integral_graph_equivalent _ sum)=> y v.
  rewrite !real_total_integrand_graph.
  have same : f y*near r (x-y)+f y*(kernel (x-y)-near r (x-y)) = f y*kernel (x-y) by ring.
  by rewrite same.
have [a [b [w [a0 [b_cap [_ [_ total]]]]]]] := decompose 1 ltr01.
pose h x := a x+b x.
have h0 x : 0 <= h x := addr_ge0 (a0 x) (andP (b_cap x)).1.
exists h; split; first exact h0.
split; first exact total.
apply: (@oneil_order_one_convolution_weak_bound_almost R E mu h m M K m1 measure_mu M0 K0 h0)=> r r0.
have [a' [b' [w' [a'0 [b'_cap [int_a' [cap_w' total']]]]]]] := decompose r r0.
exists a',b',w'; split; first exact a'0.
split; last by split.
apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_and measure_mu total total'))=> x [u v].
have equal := EFin_inj (measure_integral_unique u v).
split; last exact: (andP (b'_cap x)).2.
change (is_true (h x <= a' x+b' x)).
by rewrite /h equal.
Qed.

End EuclideanOrderOneWeakConvolution.
