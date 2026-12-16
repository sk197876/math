(** Grafakos (2014), Theorem 2.2.14(1), p. 112.
    Fubini applied to a bounded real component of the Fourier kernel.
    The two iterated integrals have the same finite value. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanLebesgueHaar RealMetricBackground
  MeasureUP MeasureIntegralUP MeasureIntegralAlmostEquality MeasureAlmostUP MeasureAlmostBasic
  ProductMeasure ProductBorelRegularity ProductFunctionFubini
  BorelRegularMeasureUP BorelFunctionUP BorelFunctionBasic TopologicalProductMaps BorelFiniteRealProduct
  SobolevTaylorMeasurability CountablyMeasurableUP CountablyMeasurableProduct CountablyMeasurableFunctions
  LebesgueProductIntegrands ExtendedRealOrderTopology PartialFunctionUP
  PartialProductSections ParameterizedIntegral ParameterizedIntegralUP
  NonnegativeSeparatedIntegral SummableRealFunctionUP SummableRealArithmetic
  VectorDaniellPairingMeasurability MeasureIntegralGraphEquivalence.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierExchange.
Variables (R : realType) (n : nat).
Local Notation T := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation M := (real_line_metric R).
Local Notation TT := [the topologicalType of (T*T)%type].
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation nu := (product_measure hLeb hLeb).
Local Notation hn := (product_measure_is_measure hLeb hLeb).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Variables (f g : T -> M) (k : TT -> M).
Local Notation F p := (k p*(f p.1*g p.2)).
Local Notation J := (real_total_integrand (fun p : T*T => F p)).

Theorem grafakos_2_2_14_kernel_exchange a b (Sf Sg : T -> R) :
  is_borel_function f -> is_borel_function g -> is_borel_function k ->
  (forall p, `|k p| <= 1) ->
  Int (fun x => `|f x|) a -> Int (fun y => `|g y|) b ->
  (forall y, Int (fun x => k (x,y)*f x) (Sf y)) ->
  (forall x, Int (fun y => k (x,y)*g y) (Sg x)) ->
  exists c : R, Int (fun x => f x*Sg x) c /\ Int (fun y => g y*Sf y) c.
Proof.
move=> hf hg hk hBound ha hb hF hG.
have [D hD] := @euclidean_countable_open_base R n.
have hReg := @product_measure_borel_regular R T T Leb Leb hLeb hLeb D D hD hD
  (@euclidean_lebesgue_borel_regular R n) (@euclidean_lebesgue_borel_regular R n).
have hFB := @borel_function_composition TT T M _ f
  (continuous_borel_function (@first_projection_continuous T T)) hf.
have hGB := @borel_function_composition TT T M _ g
  (continuous_borel_function (@second_projection_continuous T T)) hg.
have hJ := @sobolev_borel_scalar_integrand_measurable R TT nu hn
  (borel_regular_borel_measurable hn hReg) _
  (@borel_finite_real_product R TT _ _ hk (@borel_finite_real_product R TT _ _ hFB hGB)).
have hProduct := @nonnegative_separated_integral R T T Leb Leb hLeb hLeb
  (fun x => `|f x|) (fun y => `|g y|) a b (fun _ => normr_ge0 _) (fun _ => normr_ge0 _) ha hb.
have hDom p : `|F p| <= `|f p.1|*`|g p.2|.
  rewrite !normrM.
  have h := @ler_wpM2r R _ (mulr_ge0 (normr_ge0 (f p.1)) (normr_ge0 (g p.2))) _ _ (hBound p).
  by rewrite mul1r in h.
have [c [hc _]] := @real_total_dominated_integral R [the choiceType of (T*T)%type]
  nu hn _ _ _ hJ hProduct hDom.
have hSource := @product_whole_countably_measurable R T T Leb Leb hLeb hLeb
  (@euclidean_lebesgue_countably_measurable R n) (@euclidean_lebesgue_countably_measurable R n).
have hCount := @countably_measurable_function_on_countable_source R [the choiceType of (T*T)%type]
  (extended_real_line R) nu hn 0 J (@extended_real_zero_closed R) hSource hJ.
have [hRows hCols] := @product_function_fubini R T T Leb Leb hLeb hLeb J c%:E hc hCount.
exists c; split.
- apply: (@measure_integral_almost_equal R T Leb hLeb _ _ _ hRows).
  apply: (@measure_almost_everywhere_mono R T Leb hLeb _ _ _ (measure_almost_everywhere_true hLeb))=> x _.
  have h := @real_total_integral_scale R T Leb hLeb _ _ (f x) (hG x).
  have hRow : is_measure_integral Leb (partial_product_vertical_section J x) (f x*Sg x)%:E.
    apply: (measure_integral_graph_equivalent _ h)=> y z.
    have e : f x*(k (x,y)*g y) = F (x,y) by rewrite /=; ring.
    change (partial_function_graph (real_total_integrand (fun w : T => f x*(k (x,w)*g w))) y z <->
      partial_function_graph J (x,y) z).
    by rewrite !real_total_integrand_graph e.
  exists (f x*Sg x)%:E; split; last by rewrite real_total_integrand_graph.
  exact: (parameterized_integral_specification Leb (partial_product_vertical_section J) x _).2 hRow.
apply: (@measure_integral_almost_equal R T Leb hLeb _ _ _ hCols).
apply: (@measure_almost_everywhere_mono R T Leb hLeb _ _ _ (measure_almost_everywhere_true hLeb))=> y _.
have h := @real_total_integral_scale R T Leb hLeb _ _ (g y) (hF y).
have hCol : is_measure_integral Leb (partial_product_horizontal_section J y) (g y*Sf y)%:E.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  have e : g y*(k (x,y)*f x) = F (x,y) by rewrite /=; ring.
  change (partial_function_graph (real_total_integrand (fun w : T => g y*(k (w,y)*f w))) x z <->
    partial_function_graph J (x,y) z).
  by rewrite !real_total_integrand_graph e.
exists (g y*Sf y)%:E; split; last by rewrite real_total_integrand_graph.
exact: (parameterized_integral_specification Leb (partial_product_horizontal_section J) y _).2 hCol.
Qed.
End FourierExchange.
