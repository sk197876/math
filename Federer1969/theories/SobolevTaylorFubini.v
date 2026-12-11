(** Federer (1969), 5.2.4, p. 538, interchange of the point and
    segment parameters in the integral of the Taylor remainder. *)
From mathcomp Require Import all_boot all_order all_algebra reals
  constructive_ereal classical_sets topology.
From Federer Require Import ExtendedRealOrderTopology PartialFunctionUP
  PartialExtendedOrderLoci MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralComparison
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  MeasureNonnegativeIntegral CountablyMeasurableUP ProductMeasure
  PartialProductSections ParameterizedIntegral ParameterizedIntegralLaws
  ProductFunctionFubini SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [sobolev_taylor_remainder_fubini_bound]: the first two
    inequalities for the integrated remainder in Federer 5.2.4,
    p. 538. In the first order of integration the inner integral
    is the scalar bound along a segment. In the second order its
    integral over spatial points is bounded by a temporal weight.
    This uses 2.6.2(4) even before finiteness of the joint integral
    has been shown. *)
Lemma sobolev_taylor_remainder_fubini_bound (R : realType)
    (X T : choiceType) (mu : set X -> \bar R) (nu : set T -> \bar R)
    (hm : is_measure mu) (hn : is_measure nu) (F : X*T -> R)
    (rem : X -> R) (W : T -> R) (C : R) :
  (forall p, (0 <= F p)%R) ->
  is_countably_measure_measurable_function (product_measure hm hn)
    (0 : extended_real_line R) (real_total_integrand F) ->
  measure_almost_everywhere mu [set x |
    is_measure_integral nu (real_total_integrand (fun t => F (x,t))) (rem x)%:E] ->
  measure_almost_everywhere nu [set t |
    exists a : \bar R, is_measure_integral mu
      (real_total_integrand (fun x => F (x,t))) a /\ a <= (W t)%:E] ->
  is_measure_integral nu (real_total_integrand W) C%:E ->
  exists c : R, is_measure_integral mu (real_total_integrand rem) c%:E /\
    (0 <= c <= C)%R.
Proof.
move=> hF hMeas hVert hHoriz hW.
pose Fp := real_total_integrand F.
pose product := product_measure hm hn.
have hProduct := product_measure_is_measure hm hn.
have hSign : measure_almost_everywhere product (partial_extended_nonnegative_locus Fp).
  apply: (@measure_almost_everywhere_mono R (X*T)%type product hProduct setT _ _
    (measure_almost_everywhere_true hProduct))=> p _.
  exists (F p)%:E; by rewrite /Fp real_total_integrand_graph lee_fin.
have [hi hi0] := @nonnegative_measurable_function_integral R (X*T)%type product
  hProduct Fp (countably_measurable_function_measurable hMeas) hSign.
pose value := measure_lower_integral product Fp.
have [hTime hSpace] := @product_function_fubini R X T mu nu hm hn Fp value hi hMeas.
pose H := parameterized_integral mu (partial_product_horizontal_section Fp).
have hle : measure_almost_everywhere nu (partial_extended_le_locus H (real_total_integrand W)).
  apply: (@measure_almost_everywhere_mono R T nu hn _ _ _ hHoriz)=> t [a [hta htaLe]].
  exists a,(W t)%:E; split.
  - apply: (parameterized_integral_specification _ _ _ _).2.
    exact: (measure_integral_graph_equivalent (fun x z => iff_refl _) hta).
  - rewrite real_total_integrand_graph; by split.
have hBound := @measure_integral_monotone R T nu hn H (real_total_integrand W)
  value C%:E hSpace hW hle.
have hFinite : value \is a fin_num.
  by rewrite (ge0_fin_numE hi0); exact: le_lt_trans hBound (ltry _).
pose c := fine value.
have hc : value = c%:E by rewrite /c fineK.
exists c; split.
- rewrite -hc.
  apply: (@measure_integral_almost_equal R X mu hm _ _ value hTime).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hVert)=> x hx.
  exists (rem x)%:E; split.
  + apply: (parameterized_integral_specification _ _ _ _).2.
    exact: (measure_integral_graph_equivalent (fun t z => iff_refl _) hx).
  + by rewrite real_total_integrand_graph.
- change (is_true ((0 <= value)%E)) in hi0.
  rewrite hc lee_fin in hi0.
  rewrite hc lee_fin in hBound.
  by rewrite hi0 hBound.
Qed.
