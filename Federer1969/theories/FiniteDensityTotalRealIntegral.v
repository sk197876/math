(** Federer (1969), 4.1.28, p. 386:
    change from the original variation
    to its finite Hausdorff carrier
    without assuming carrier measurability of
    a tested scalar weight. Reuse
    3.2.6 and the exact finite-real
    integral graph of 2.4.10. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialFunctionExtensionality
  PartialExtendedOrderLoci PartialDensityProduct MeasureUP MeasureAlmostUP
  MeasureDensityUP BorelRegularMeasureUP MeasurableFunctionUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence CountablyMeasurableUP
  SummableRealFunctionUP RealFiniteDensityIntegral FiniteDensityIntegralTransformation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

(** Source for [finite_density_total_real_integral_iff]:
    the original all-test integral substitution
    in (5) implies (4), 4.1.28,
    p. 386. The scalar function
    is arbitrary; actual integral existence
    supplies the needed measurability in
    the already proved change-of-density theorem. *)
Theorem finite_density_total_real_integral_iff (R:realType) (X:metricType R)
    (mu nu:set X->\bar R) (k f:X->R):
  is_measure mu->is_borel_regular_measure mu->is_borel_regular_measure nu->
  is_measure_density mu (real_total_integrand k) nu->
  is_measure_measurable_function mu (real_total_integrand k)->
  measure_almost_everywhere mu [set x|exists r:R,0<=r /\
    partial_function_graph (real_total_integrand k) x r%:E]->
  measure_countably_measurable nu setT->forall a,
  is_measure_integral nu (real_total_integrand f) a<->
  is_measure_integral mu (real_total_integrand (fun x=>f x*k x)) a.
Proof.
move=>hMu hMuBorel hNuBorel hDensity hK hFinite hCount a.
have hF:partial_function_total (fun x=>(f x)%:E:extended_real_line R)=
    real_total_integrand f.
  apply:partial_function_graph_extensionality=>x z.
  rewrite real_total_integrand_graph;by [].
have hIff:=@finite_density_arbitrary_real_weight_integral_iff R X mu nu hMu
  hMuBorel hNuBorel (real_total_integrand k) (fun x=>(f x:real_line_metric R))
  hDensity hK hFinite hCount a.
rewrite hF in hIff;split=>hIntegral.
- exact:(measure_integral_graph_equivalent
    (real_finite_density_product_graph f k) (hIff.1 hIntegral)).
- apply:hIff.2.
  apply:(@measure_integral_graph_equivalent R X mu _ _ a _ hIntegral)=>x z.
  exact:iff_sym (real_finite_density_product_graph f k x z).
Qed.
