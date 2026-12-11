(** Federer (1969), 5.2.3, p. 535: when the source or
    target is one-dimensional, every measurable Hom-valued
    field satisfies the direct energy bound. The field may
    have a proper conull domain and the values may be infinite. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerNorm InnerMetric
  SymmetricForms MeasureUP MeasureRestriction MeasureRestrictionSupport
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralScaleLaw
  MeasureIntegralComparison MeasurableFunctionUP PartialFunctionUP
  PartialNormPower PartialExtendedOrderLoci RealPower RealPowerNaturalHausdorff
  EllipticSystemForms EllipticPartialEnergy EllipticRankOneBounds EllipticLegendreNecessity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_partial_strong_energy_lower_bound_in_line_dimension]:
    the line-dimensional bound on p. 535 of Federer 5.2.3 for
    every measurable field, using the exact pointwise rank-one
    bound and the original signed integral. *)
Theorem elliptic_partial_strong_energy_lower_bound_in_line_dimension
    (R : realType) m k (U : set (R_n R m))
    (A : R_n R m -> S_m (Hom (R_n R m) (R_n R k)) R^o 2) c s b :
  let T := inner_metric_space (@euclidean_inner_productP R m) in
  let h := @euclidean_hom_inner_productP R m k in
  let mu := measure_restrict (@euclidean_lebesgue_measure R m) [set x : T | U x] in
  forall f : partial_function T (inner_metric_space h),
    m = 1%N \/ k = 1%N -> 0<c ->
    (forall x, U x -> is_strong_ellipticity_bound (A x) c) ->
    is_measure_measurable_function mu f ->
    is_measure_integral mu (partial_norm_power (inner_norm h) 2%R f) s ->
    is_measure_integral mu (elliptic_partial_energy_integrand A f f) b ->
    (c%:E * s<=b)%E.
Proof.
move=> T h mu f hDims hc hStrong hMeas hs hb.
pose hm0 := euclidean_lebesgue_is_measure R m.
pose S := [set x : T | U x].
pose hm := measure_restrict_is_measure hm0 S.
have hSup : measure_almost_everywhere mu S :=
  @measure_restrict_outside_null R T (@euclidean_lebesgue_measure R m) hm0 S (~` S)
    (fun x hx=>hx).
have hInt := @measure_integral_positive_scale R T mu hm c _ s hc hs.
apply: (@measure_integral_monotone R T mu hm _ _ _ _ hInt hb).
have hAE := measure_almost_everywhere_and hm hSup (measurable_function_domain hMeas).
apply: (measure_almost_everywhere_mono hm _ hAE)=> x [hx [v hv]].
pose q := inner_norm h v.
pose z := elliptic_form_value (A x) v v.
exists (c * q^+2)%:E,z%:E; split.
- exists (q^+2)%:E; split.
  + exists v; split=> //.
    by rewrite (real_power_natural_exponent 2%N (inner_norm_nonnegative h v)).
  + by rewrite -EFinM.
split.
- apply/elliptic_partial_energy_integrand_graph; by exists v,v.
rewrite lee_fin.
exact: (@elliptic_rank_one_bound_in_line_dimension R m k (A x) c hDims
  (fun u w=>@elliptic_legendre_necessity R m k (A x) c (hStrong x hx) u w) v).
Qed.
