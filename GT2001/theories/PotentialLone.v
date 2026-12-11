(** Gilbarg and Trudinger (2001), Lemma 7.12, pp. 159–160.
    The order-one potential on a set of finite measure, at the L1
    endpoint used to pass from smooth tests to (7.36). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions EuclideanBallVolume RealPower
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialExtendedOrderLoci MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralBounds MeasureSubsetIntegral MeasureIntegralComparison
  MeasureIntegralGraphEquivalence MeasureNonnegativeIntegral RealTotalCharacteristicBounds
  RestrictedIntegralIdentity SummableRealFunctionUP SummableRealArithmetic
  ProductMeasure ProductRectangleValue PartialProductSections ProductFunctionFubini
  InvariantProbabilityOrbitIntegral ParameterizedIntegral ParameterizedIntegralUP.
From GT2001 Require Import PotentialKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialLone.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Variables (U : set T) (v : R).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation nu := (product_measure hm hm).
Local Notation hnU := (product_measure_is_measure hm hm).
Local Notation K x y := (real_power (N (x-y)) (1-n%:R)).
Local Notation C := ((n%:R * omega) * real_power (v/omega) (n%:R)^-1).
Variable f : T -> R.
Local Notation J := (real_total_integrand (fun p : T*T => f p.2 * K p.1 p.2)).

Theorem gt_7_12_order_one_lone (a : R) :
  (0 < n)%N -> 0 < v ->
  measure_measurable Leb U -> Leb U = v%:E ->
  (forall y, 0 <= f y) ->
  is_measure_integral mu (real_total_integrand f) a%:E ->
  is_measure_measurable_function nu J ->
  exists b : R, is_measure_integral mu
    (parameterized_integral mu (partial_product_vertical_section J)) b%:E /\
    0 <= b <= C*a.
Proof.
move=> hn hv hU hVol hf hInt hJ.
have hMu : mu setT = v%:E by rewrite /measure_restrict setIT.
have hT : (setT : set (T*T)) = setT `*` setT.
  by apply/seteqP; split=> z //; split.
have hFinite : (nu setT < +oo)%E.
  by rewrite hT (@product_measure_rectangle_value R T T mu mu hm hm
    setT setT (measure_measurable_whole hm) (measure_measurable_whole hm)) hMu -EFinM ltry.
have hNonneg : measure_almost_everywhere nu (partial_extended_nonnegative_locus J).
  apply: (@real_total_nonnegative_almost R (T*T)%type nu hnU).
  by move=> [x y]; apply: mulr_ge0; [exact: hf | exact: real_power_nonnegative].
have [hProd hProd0] := @nonnegative_measurable_function_integral R (T*T)%type nu hnU J hJ hNonneg.
pose i := measure_lower_integral nu J.
have hCount := @finite_measure_function_countably_measurable R (T*T)%type nu hnU J hFinite hJ.
have [hVert hHoriz] := @product_function_fubini R T T mu mu hm hm J i hProd hCount.
pose W := parameterized_integral mu (partial_product_horizontal_section J).
have hKernel y : exists d : R,
    is_measure_integral mu (real_total_integrand (fun x : T => K x y)) d%:E /\ d <= C.
  have hMuN : is_true ((0 < (1:R)) && ((1:R) <= n%:R)) by rewrite ltr01 ler1n.
  have [d [hd hLe]] := @gt_7_32_kernel_bound R n 1 v U y hn hMuN hv hU hVol.
  exists d; split.
  - exact: ((@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hU).2 hd).
  - by rewrite invr1 mul1r div1r in hLe.
have hMajorant := @real_total_integral_scale R T mu hm f a C hInt.
have hOrder : measure_almost_everywhere mu
    (partial_extended_le_locus W (real_total_integrand (fun y => C * f y))).
  apply: (measure_almost_everywhere_mono hm _ (measure_almost_everywhere_true hm))=> y _.
  have [d [hd hBound]] := hKernel y.
  have hValue := @real_total_integral_scale R T mu hm (fun x : T => K x y) d (f y) hd.
  exists (f y*d)%:E, (C*f y)%:E; split.
  - apply/parameterized_integral_specification.
    apply: (measure_integral_graph_equivalent _ hValue)=> x z.
    by [].
  split; first by apply/real_total_integrand_graph.
  rewrite lee_fin [C * f y]mulrC.
  exact: (@ler_wpM2l R (f y) (hf y) d C hBound).
have hBound := @measure_integral_monotone R T mu hm _ _ i (C*a)%:E hHoriz hMajorant hOrder.
have hiFin : i \is a fin_num.
  rewrite (ge0_fin_numE hProd0).
  exact: le_lt_trans hBound (ltry _).
exists (fine i); rewrite fineK //.
split; first exact: hVert.
apply/andP; split.
- by rewrite -lee_fin fineK.
- by rewrite -lee_fin fineK.
Qed.
End PotentialLone.
