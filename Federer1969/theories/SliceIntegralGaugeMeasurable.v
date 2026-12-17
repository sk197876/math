(** Federer (1969), 4.3.11, p. 448: measurability of the integral
    flat distance for the ordinary integral in 4.3.9(3), p. 445.
    Pass from the approximants of 4.1.24, p. 380, by the slice
    mass bound of 4.3.2(2), pp. 438–439. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology ring.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet RealMetricBackground
  LipschitzUP LipschitzBasic CurrentSpaces CurrentMassSealed CurrentMassBasic
  NormalCurrentsUP FlatCurrentsUP RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentAlgebra RectifiableCurrentNegate RectifiableCurrentWitnesses
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentGroupSpaces IntegralFlatCurrentMetric
  EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureSubsetIntegral PartialFunctionUP PartialFunctionBasic PartialZeroExtension PartialZeroExtensionLaws
  MeasureStepIntegralIdentification MeasurableFunctionUP MeasurableAlmostModification
  MeasurableTotalBasic MeasurableTotalLimits BorelFunctionBasic ExtendedRealOrderTopology
  MetricPairDistance GeometricErrorBudget VectorDaniellPairingMeasurability
  MapSliceDefinition MapSliceSliceLaws SlicePropertiesFlat SlicePropertiesMass
  SliceIntegralGauge SliceIntegralGaugeMaps SliceIntegralExactSlices
  SliceIntegralCompactMeasurable SliceIntegralApproximantMeasurable SliceIntegralGaugeLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralGaugeMeasurable.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation p := (k+n)%N.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation ST := (real_line_metric R).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation M d := (@CurrentMass.value R h2 N d U hU).
Local Notation Flat := (@is_flat_current R h2 N p U hU).
Local Notation FlatK := (@is_flat_current_supported_in R h2 N p U hU K).
Local Notation Rect d := (@is_rectifiable_current_supported_in R h2 N d U hU K).
Local Notation IFlat := (@is_integral_flat_current_supported_in R h2 N U hU k K).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation Gauge := (@slice_integral_gauge R h2 N k U hU K).
Local Notation G := (@integral_flat_current_metric R h2 N k U hU K).
Local Notation inc := (@integral_flat_current_inclusion R h2 N k U hU K).
Local Notation Slice f hf S hS y := (@map_slice R h2 N n k U hU f hf S hS y).
Local Notation Approx := (@is_rectifiable_image_approximant R h2 N p U hU K).
Variables f g : X -> Y.
Hypotheses (hf : @is_locally_metric_lipschitz R XT YT U f)
  (hg : @is_locally_metric_lipschitz R XT YT U g).
Variables Lf Lg : R.
Hypotheses (hLf : @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) f Lf)
  (hLg : @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) g Lg).

(** Source for [slice_integral_approximant_distance]: supporting step for the
    compact flat summability and approximation in Federer 4.3.2(5), pp.
    438–439, for the integral flat estimate of 4.3.11, p. 448. *)
Local Lemma slice_integral_approximant_distance (Q : C p) (hQ : Flat Q) :
  Approx Q -> is_measure_measurable_function Leb
    (partial_function_total (fun y : YT => (fine (Gauge (Slice g hg Q hQ y-Slice f hf Q hQ y)) : ST))).
Proof.
move=> ha.
have [s [[hs [I [A [hA hCoverA]]]] eA]] := @slice_integral_approximant_measurable R h2 N n k U hU K g hg Q hQ ha.
have [t [[ht [J [B [hB hCoverB]]]] eB]] := @slice_integral_approximant_measurable R h2 N n k U hU K f hf Q hQ ha.
have hPair := @slice_compact_fields_pair R YT G G Leb hLeb 0 0 I J A B hA hB s t hs ht hCoverA hCoverB.
have hMeas := @measurable_total_borel_postcomposition R YT (G*G)%type ST Leb hLeb
  (fun y => (s y,t y)) (fun w => mdist w.1 w.2) hPair
  (continuous_borel_function (@metric_pair_distance_continuous R G)).
apply: (@measurable_function_almost_equal R YT ST Leb hLeb _ _ hMeas).
apply: (measure_almost_everywhere_mono hLeb _ (measure_almost_everywhere_and hLeb eA eB)).
move=> y [hy hz]; exists (mdist (s y) (t y)); split; first by [].
change (fine (Gauge (Slice g hg Q hQ y-Slice f hf Q hQ y)) = mdist (s y) (t y)).
by rewrite -hy -hz slice_integral_gauge_distance.
Qed.

(** Source for [slice_integral_gauge_difference_measurable]: apply the
    mass-limit argument of 4.3.2(2), pp. 438–439, to the ordinary
    integral in 4.3.9(3), p. 445, with the gauge of 4.3.11, p. 448. *)
Theorem slice_integral_gauge_difference_measurable (T : C p) (hT : Flat T) :
  Rect p T -> @is_measure_measurable_function R YT (extended_real_line R) Leb
    (partial_function_total (fun y : YT => (Gauge (Slice g hg T hT y-Slice f hf T hT y) : extended_real_line R))).
Proof.
exact: (@slice_integral_gauge_difference_measurable_limit R h2 N n k U hU K f g hf hg
  Lf Lg hLf hLg slice_integral_approximant_distance T hT).
Qed.
End SliceIntegralGaugeMeasurable.
