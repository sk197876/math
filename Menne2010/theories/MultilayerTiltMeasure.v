(** Menne (2010), p. 370 and proof of Lemma 3.6, p. 381. The
    tilt over base sets is the pushforward of the continuous
    nonnegative Grassmann distance times the ambient varifold.
    Its Radon property gives the limit from below at open balls. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  RealMetricBackground MeasureUP MeasureDensity MeasurePushforward ContinuousRadonDensity
  RadonMeasureUP RadonProperPushforward SummableRealFunctionUP
  MeasureScaleIntegral MeasureSubsetIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureBoundGraphEquivalence MeasurableGraphEquivalence
  PartialFunctionUP PartialFunctionPrecomposition PartialZeroExtension MeasurableFunctionUP
  MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci NuDeformationWeightTransport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRadonMeasures
  AllardVarifoldBlowup AllardLocalVarifoldSimilarity.
From Menne2010 Require Import MultilayerStatements ConeLowerBoundProof WeakLimitFlatPlanes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerTiltMeasure.
Variables (R : realType) (k l : nat).
Local Notation n := (k+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (T : projection_grassmann R n k) (V : set GB -> \bar R).

Theorem menne_tilt_measure_radon : is_varifold V ->
  is_measure (menne_tilt_measure T V) /\ is_radon_measure (menne_tilt_measure T V).
Proof.
move=> [measure_V radon_V].
pose w (z : GB) : R^o := menne_tilt_weight T z.
have continuous_w : continuous w.
  have -> : w = fun z : GB => (mdist T z.2 : R^o).
    by apply: funext=> z; rewrite /w menne_tilt_weightE.
  exact: (@menne_ambient_tilt_continuous R k n T).
have nonnegative z : 0 <= w z by rewrite /w menne_tilt_weightE mdist_ge0.
pose lambda := measure_with_density V (real_total_integrand w).
have measure_lambda : is_measure lambda.
  exact: (@measure_with_density_is_measure R GB V measure_V (real_total_integrand w)
    (@continuous_radon_density_nonnegative R GB V measure_V w nonnegative)).
have [D [countable_D dense_D]] := @grassmann_bundle_separable R n k.
have [C [O [compact_C [open_O [cover_C cover_O]]]]] :=
  @separable_locally_compact_compact_open_cover R GB D countable_D dense_D (@grassmann_bundle_locally_compact R n k).
have radon_lambda : is_radon_measure lambda.
  exact: (@continuous_radon_density_radon R GB V measure_V radon_V w continuous_w nonnegative C O
    compact_C (fun i => (open_O i).1) (fun i => (open_O i).2) cover_C cover_O).
split; first exact: (@measure_pushforward_is_measure R GB X pi lambda measure_lambda).
exact: (@proper_continuous_radon_pushforward R GB X lambda measure_lambda radon_lambda pi
  (@euclidean_metric_hausdorff R n) (@euclidean_metric_locally_compact R n)
  (@grassmann_bundle_point_continuous R n k) (@grassmann_bundle_point_proper R n k)).
Qed.

Lemma menne_tilt_blowup (a : R_n R n) (c : R) (A : set X) :
  is_varifold V -> 0 < c -> open A ->
  menne_tilt_measure T (varifold_blowup V a c) A =
    ((c^+k)%:E * menne_tilt_measure T V ((@allard_similarity R n c a) @^-1` A))%E.
Proof.
move=> is_V c0 open_A.
pose f := @allard_similarity R n c a.
pose fs := @allard_bundle_similarity R n k c a.
pose w := real_total_integrand (menne_tilt_weight T).
pose B := pi @^-1` A.
pose B' := fs @^-1` B.
pose W := measure_pushforward fs V.
have measure_V := varifold_measure is_V.
have radon_V := varifold_radon is_V.
have measure_W := @measure_pushforward_is_measure R GB GB fs V measure_V.
have power_positive : 0 < c^+k := exprn_gt0 k c0.
have continuous_w : continuous (fun z : GB => (menne_tilt_weight T z : R^o)).
  have -> : (fun z : GB => (menne_tilt_weight T z : R^o)) = fun z : GB => (mdist T z.2 : R^o).
    by apply: funext=> z; rewrite menne_tilt_weightE.
  exact: (@menne_ambient_tilt_continuous R k n T).
have measured_w := @continuous_radon_density_measurable R GB V measure_V radon_V _ continuous_w.
have open_B : open B := (@continuousP GB X pi).1 (@grassmann_bundle_point_continuous R n k) _ open_A.
have measured_B' : measure_measurable V B'.
  apply: (@radon_open_measurable R GB V radon_V B').
  exact: (@continuousP GB GB fs).1 (@allard_bundle_similarity_continuous R n k c a c0) B open_B.
have same z e : partial_function_graph (partial_function_precompose fs w) z e <-> partial_function_graph w z e.
  by [].
have measured_composed := measurable_function_graph_equivalent (fun z e => iff_sym (same z e)) measured_w.
have nonnegative : measure_almost_everywhere V (partial_extended_nonnegative_locus (partial_function_precompose fs w)).
  apply: (measure_almost_everywhere_mono measure_V _ (measure_almost_everywhere_true measure_V))=> z _.
  exists (menne_tilt_weight T z)%:E; split.
  - by apply/same/real_total_integrand_graph.
  - by rewrite lee_fin menne_tilt_weightE mdist_ge0.
have unscaled := @nu_deformation_subset_pushforward_upper_integral R GB GB V measure_V fs w B
  measured_B' measured_composed nonnegative.
have same_subset : measure_subset_upper_integral V B' (partial_function_precompose fs w) =
    measure_subset_upper_integral V B' w.
  apply: measure_upper_integral_graph_equivalent=> z e; rewrite !partial_function_zero_extension_graph.
  split.
  - move=> [[in_B graph]|off]; last by right.
    by left; split=> //; exact: (same z e).1 graph.
  - move=> [[in_B graph]|off]; last by right.
    by left; split=> //; exact: (same z e).2 graph.
rewrite same_subset in unscaled.
rewrite (@allard_blowup_similarity R n k c a c0 V is_V) /menne_tilt_measure /measure_pushforward -/B.
rewrite !measure_with_density_laws -/w -/W.
change (measure_subset_upper_integral (measure_scale (c^+k) W) B w =
  ((c^+k)%:E * measure_subset_upper_integral V B' w)%E).
rewrite -unscaled /measure_subset_upper_integral.
apply: measure_upper_integral_unique (measure_upper_integral_specification _ _) _.
exact: (@measure_scale_upper_integral R GB W measure_W (c^+k) power_positive _ _
  (measure_upper_integral_specification _ _)).
Qed.

End MultilayerTiltMeasure.
