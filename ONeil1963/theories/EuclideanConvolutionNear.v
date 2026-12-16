(** O'Neil (1963), Lemma 1.4 and Theorem 2.6. The convolution
    with the inner part of the order-one kernel has an actual
    integral bounded by the product of the two L¹ integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanBallVolume InnerMetric EssentialKernelRadialPowerIntegral RealPower
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureIntegralUP MeasureIntegralBounds MeasureIntegralComparison
  MeasureIntegralGraphEquivalence MeasureNonnegativeIntegral MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  MeasurableFunctionUP PartialExtendedOrderLoci RealTotalCharacteristicBounds SummableRealFunctionUP SummableRealArithmetic
  ProductMeasure ProductRectangleValue PartialProductSections ProductFunctionFubini InvariantProbabilityOrbitIntegral
  ParameterizedIntegral ParameterizedIntegralUP.
From ONeil1963 Require Import EuclideanKernelSection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EuclideanConvolutionNear.
Variables (R : realType) (m : nat).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Local Notation near r := (@essential_kernel_ball_power_integrand R m (1-m%:R) r).
Local Notation bound r := (m%:R*euclidean_unit_ball_volume R m*r).
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation nu := (product_measure measure_mu measure_mu).
Local Notation measure_nu := (product_measure_is_measure measure_mu measure_mu).
Variable f : E -> R.
Local Notation kernel r := (real_total_integrand (fun p : E*E => f p.2*near r (p.1-p.2))).

Theorem oneil_2_6_inner_convolution_lone (r a : R) :
  (0 < m)%N -> 0 < r -> measure_measurable Leb U -> (Leb U < +oo)%E ->
  (forall y, 0 <= f y) -> is_measure_integral mu (real_total_integrand f) a%:E ->
  is_measure_measurable_function nu (kernel r) ->
  exists b : R, is_measure_integral mu
    (parameterized_integral mu (partial_product_vertical_section (kernel r))) b%:E /\
    0 <= b <= bound r*a.
Proof.
move=> m0 r0 measured_U finite_U f0 int_f measured_kernel.
have finite_mu : mu setT \is a fin_num.
  rewrite /measure_restrict setIT (ge0_fin_numE (measure_nonnegative measure_Leb _)).
  exact finite_U.
have whole : (setT : set (E*E)) = setT `*` setT by apply/seteqP; split=> z //; split.
have finite_nu : (nu setT < +oo)%E.
  rewrite whole (@product_measure_rectangle_value R E E mu mu measure_mu measure_mu setT setT
    (measure_measurable_whole measure_mu) (measure_measurable_whole measure_mu)).
  by rewrite -{1 2}(fineK finite_mu) -EFinM ltry.
have near0 x : 0 <= near r x.
  by rewrite /essential_kernel_ball_power_integrand; case: ifP=> _; [exact: real_power_nonnegative|exact: lexx].
have nonnegative := @real_total_nonnegative_almost R (E*E)%type nu measure_nu
  (fun p => f p.2*near r (p.1-p.2)) (fun p => mulr_ge0 (f0 p.2) (near0 (p.1-p.2))).
have [product_integral nonnegative_value] := @nonnegative_measurable_function_integral R (E*E)%type nu measure_nu
  (kernel r) measured_kernel nonnegative.
pose value := measure_lower_integral nu (kernel r).
have countably_measured := @finite_measure_function_countably_measurable R (E*E)%type nu measure_nu
  (kernel r) finite_nu measured_kernel.
have [vertical horizontal] := @product_function_fubini R E E mu mu measure_mu measure_mu
  (kernel r) value product_integral countably_measured.
pose h := parameterized_integral mu (partial_product_horizontal_section (kernel r)).
have int_bound := @real_total_integral_scale R E mu measure_mu f a (bound r) int_f.
have comparison : measure_almost_everywhere mu (partial_extended_le_locus h
    (real_total_integrand (fun y => bound r*f y))).
  apply: (measure_almost_everywhere_mono measure_mu _ (measure_almost_everywhere_true measure_mu))=> y _.
  have [d [int_near /andP[_ cap]]] := @oneil_2_6_order_one_near_section R m U y r m0 r0 measured_U.
  have int_section := @real_total_integral_scale R E mu measure_mu (fun x => near r (x-y)) d (f y) int_near.
  exists (f y*d)%:E, (bound r*f y)%:E; split.
  - apply/parameterized_integral_specification.
    by apply: (measure_integral_graph_equivalent _ int_section)=> x z.
  split; first by rewrite real_total_integrand_graph.
  rewrite lee_fin [bound r*f y]mulrC.
  exact: (@ler_wpM2l R (f y) (f0 y) _ _ cap).
have majorant := @measure_integral_monotone R E mu measure_mu _ _ value _ horizontal int_bound comparison.
have finite_value : value \is a fin_num.
  by rewrite (ge0_fin_numE nonnegative_value); exact: le_lt_trans majorant (ltry _).
exists (fine value); rewrite fineK //.
split; first exact vertical.
apply/andP; split.
- by rewrite -lee_fin fineK.
by rewrite -lee_fin fineK.
Qed.

End EuclideanConvolutionNear.
