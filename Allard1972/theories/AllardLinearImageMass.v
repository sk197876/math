(** Allard (1972), 3.5(3), pp. 432–433, for the mass
    of the image of a series of finite rectifiable carriers
    under a linear map. Apply the area formula to each
    summand and then add the fibre counts with the original
    coefficients. The countable sums include infinite fibres. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom EuclideanLinearJacobian NormDifferentialUP LipschitzUP BorelFunctionUP BorelFunctionBasic
  MetricSubsetBackground ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialFunctionExtensionality PartialFunctionSourceRestriction PartialMappingMultiplicity
  HausdorffMeasure RectifiableSetUP MeasureRectifiableSubset MeasureUP MeasureBasic MeasureAlmostUP
  MeasurableFunctionUP
  MeasureDensity MeasureSubsetIntegral MeasureIntegralUP MeasureNonnegativeIntegral
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  PartialZeroExtension PartialExtendedOrderLoci
  MeasureNonnegativeZero ContinuousRadonDensity CountingMeasure
  NonnegativeSum SummableRealFunctionUP TotalNonnegativeExtendedScaleIntegral
  TotalNonnegativeSeriesIntegral.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds
  AllardSetVarifold AllardRectifiableSum AllardImageVarifoldMaps AllardLinearCarrierArea
  AllardLinearFibreMultiplicity AllardRectifiableSeriesIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LinearImageMass.
Variables (R : realType) (k n m : nat).
Local Notation IP t := (@euclidean_inner_productP R t).
Local Notation X := (inner_metric_space (IP n)).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation HX := (@hausdorff_measure R X k).
Local Notation HY := (@hausdorff_measure R Y k).
Variables (V : set GB -> \bar R) (L : Hom (R_n R n) (R_n R m)).
Variables (A : nat -> set X) (c : nat -> R).
Local Notation v i := (@set_varifold R n k (A i)).
Local Notation J := (fun z : GB => euclidean_linear_jacobian k (hom_comp L (set_val z.2))).
Local Notation Jint := (real_total_integrand J).
Local Notation fibre y := [set x : X | L x = y].
Local Notation theta := (@rectifiable_sum_density R n c A).

Theorem allard_3_5_3_linear_image_mass :
  (k <= n)%N -> is_varifold V -> (forall i, 0 < c i) ->
  (forall i, is_measure_m_rectifiable HX k (A i) /\ measure_measurable HX (A i)) ->
  (forall B, V B = nonnegative_sum [set: nat] (fun i => (c i)%:E * v i B)%E) ->
  norm_bounded_linear (inner_norm (IP n)) (inner_norm (IP m)) L ->
  is_metric_lipschitz setT (L : X -> Y) ->
  is_measure_integral HY
    (partial_function_total (fun y : Y => nonnegative_sum (fibre y) theta : extended_real_line R))
    (measure_with_density V Jint setT).
Proof.
move=> dimension is_V positive_c carrier series bounded_L lipschitz_L.
have measure_HX := @hausdorff_measure_is_measure R X k.
have measure_HY := @hausdorff_measure_is_measure R Y k.
have rectifiable i : @is_locally_rectifiable_set R n k (A i).
  split; first exact: (carrier i).2.
  move=> C _; apply: measure_rectifiable_subset (carrier i).1.
  by move=> x [].
have is_v i : is_varifold (v i) := set_varifold_is_varifold (rectifiable i).
have continuous_J : continuous (J : GB -> R^o).
  apply: jacobian_param_continuous; first exact: cst_continuous.
  - exact: (continuous_function_composition (@grassmann_bundle_plane_continuous R n k)
      (@metric_subset_inclusion_continuous R _ _)).
  - by move=> z; exact: projection_grassmannP.
have borel_J : is_borel_function (J : GB -> R^o) := continuous_borel_function continuous_J.
have J0 (z : GB) : 0 <= J z by exact: euclidean_linear_jacobian_nonnegative.
have measurable_J W : is_varifold W -> is_measure_measurable_function W Jint.
  by move=> is_W; exact: varifold_borel_measurable is_W borel_J.
pose a i := measure_lower_integral (v i) Jint.
have integral_v i : is_measure_integral (v i) Jint (a i).
  have measure_i := varifold_measure (is_v i).
  have nonnegative := @continuous_radon_density_nonnegative R GB (v i) measure_i J J0.
  exact: (nonnegative_measurable_function_integral measure_i
    (measurable_J _ (is_v i)) nonnegative).1.
have representation : Jint = partial_function_total (fun z => (J z)%:E : extended_real_line R).
  apply: partial_function_graph_extensionality=> z t.
  by rewrite real_total_integrand_graph.
have sum_value : measure_with_density V Jint setT = nonnegative_sum [set: nat] (fun i => (c i)%:E * a i)%E.
  have summation : is_measure_integral V Jint
      (nonnegative_sum [set: nat] (fun i => (c i)%:E * a i)%E).
    rewrite representation in integral_v *.
    apply: (@allard_rectifiable_series_integral R GB V (fun i => v i) c _ a (varifold_measure is_V)
      (fun i => varifold_measure (is_v i)) (fun i => ltW (positive_c i)) series).
    - by rewrite -representation; exact: measurable_J.
    - by move=> z; rewrite lee_fin.
    - exact: integral_v.
  rewrite (measure_with_density_laws V _ setT) /measure_subset_upper_integral.
  have all : partial_function_zero_extension (0 : extended_real_line R) setT Jint = Jint.
    apply: partial_function_graph_extensionality=> z s.
    by rewrite partial_function_zero_extension_graph /=; tauto.
  rewrite all; exact: measure_upper_integral_unique (measure_upper_integral_specification _ _) summation.2.1.
pose count i (y : Y) := (counting_measure (fibre y `&` A i) : extended_real_line R).
have integral_count i : is_measure_integral HY (partial_function_total (count i)) (a i).
  have area := (@allard_3_5_3_linear_carrier_area R k n m (A i) L (a i)
    dimension (carrier i).1 (carrier i).2 bounded_L lipschitz_L borel_J).1 (integral_v i).
  apply: (measure_integral_graph_equivalent _ area)=> y z.
  change (counting_measure (partial_mapping_fibre (partial_function_source_restrict (A i)
    (partial_function_total (L : X -> Y))) y) = z <-> count i y = z).
  rewrite partial_mapping_fibre_source_restrict setIC.
  by [].
have nonnegative_count i y : (0 <= count i y)%E.
  exact: (@measure_nonnegative R X (@counting_measure R X) (counting_measure_is_measure R X) _).
have scaled i := @total_nonnegative_extended_scale_integral R Y HY measure_HY (count i) (a i)
  (c i)%:E (nonnegative_count i) (integral_count i) (ltac:(by rewrite lee_fin ltW)).
have nonnegative_scaled i y : (0 <= (c i)%:E * count i y)%E.
  apply: mule_ge0; first by rewrite lee_fin ltW //; exact: positive_c.
  exact: (nonnegative_count i y).
have target := @total_nonnegative_series_integral R Y HY measure_HY _ _ nonnegative_scaled scaled.
rewrite sum_value.
apply: (measure_integral_graph_equivalent _ target)=> y s.
change (nonnegative_sum setT (fun i => (c i)%:E * count i y)%E = s <->
  nonnegative_sum (fibre y) theta = s).
have regroup := @allard_fibre_series_multiplicity R X Y (L : X -> Y) A c y (fun i => ltW (positive_c i)).
by rewrite /count regroup.
Qed.

End LinearImageMass.
