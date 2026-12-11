(** Giusti (2003), Lemma 3.3, p. 91. In the induction proof,
    integrate the coordinate-line Hölder bound to majorise the
    product integral. Nonnegative Fubini applies before finiteness
    of the product integral is known. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralComparison MeasureNonnegativeIntegral MeasureIntegralGraphEquivalence ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic CountablyMeasurableUP PartialExtendedOrderLoci
  ProductMeasure ProductFunctionFubini PartialProductSections ParameterizedIntegral ParameterizedIntegralLaws
  SummableRealFunctionUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Theorem giusti_3_3_nonnegative_product_integral_bound (R : realType) (X T : choiceType)
    (mu : set X -> \bar R) (nu : set T -> \bar R) (hm : is_measure mu) (hn : is_measure nu)
    (F : X*T -> R) (g : X -> R) c :
  (forall z, 0 <= F z) ->
  is_countably_measure_measurable_function (product_measure hm hn) (0%E : extended_real_line R)
    (real_total_integrand F) ->
  measure_almost_everywhere mu [set x | exists d : \bar R,
    is_measure_integral nu (real_total_integrand (fun t => F (x,t))) d /\ (d <= (g x)%:E)%E] ->
  is_measure_integral mu (real_total_integrand g) c%:E ->
  exists b, is_measure_integral (product_measure hm hn) (real_total_integrand F) b%:E /\ 0 <= b <= c.
Proof.
move=> hF hMeas hVert hc.
pose rho := product_measure hm hn.
have hrho := product_measure_is_measure hm hn.
pose f := real_total_integrand F.
have hPos : measure_almost_everywhere rho (partial_extended_nonnegative_locus f).
  apply: (@measure_almost_everywhere_mono R (X*T)%type rho hrho setT _ _ (measure_almost_everywhere_true hrho))=> z _.
  exists (F z)%:E; by rewrite /f real_total_integrand_graph lee_fin.
have [hi hi0] := @nonnegative_measurable_function_integral R (X*T)%type rho hrho f
  (countably_measurable_function_measurable hMeas) hPos.
pose b := measure_lower_integral rho f.
have [hOuter _] := @product_function_fubini R X T mu nu hm hn f b hi hMeas.
pose h := parameterized_integral nu (partial_product_vertical_section f).
have hLe : measure_almost_everywhere mu (partial_extended_le_locus h (real_total_integrand g)).
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hVert)=> x [d [hd hB]].
  exists d,(g x)%:E; split.
  - apply: (parameterized_integral_specification _ _ _ _).2.
    exact: (measure_integral_graph_equivalent (fun t y => iff_refl _) hd).
  by rewrite real_total_integrand_graph; split.
have hBound := @measure_integral_monotone R X mu hm h (real_total_integrand g) b c%:E hOuter hc hLe.
have hFin : b \is a fin_num by rewrite (ge0_fin_numE hi0); exact: le_lt_trans hBound (ltry _).
have e : b=(fine b)%:E by rewrite fineK.
exists (fine b); split; first by rewrite -e.
by rewrite -!lee_fin -e hi0 hBound.
Qed.
