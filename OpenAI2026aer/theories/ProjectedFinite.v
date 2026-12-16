(** OpenAI (2026), Lemma 2.5. The extended and the real
    counts agree almost everywhere on the base. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightProjectorPairings.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic.
From Allard Require Import AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import LocalArea FibreCount ImageComparison.
From OpenAI2026aer Require Import ReferenceWeight TubeComparison.
From Federer Require Import MeasureIntegralAlmostEquality RealSubsetIntegralGraph MeasureSubsetIntegral
  PartialZeroExtension MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  MeasureBasic CompactMaximum SubmanifoldBorel StieltjesDaniellIntegral
  PartialFunctionUP MeasureRestriction BorelFamilyBasic BorelFunctionBasic.
From OpenAI2026aer Require Import DensityCount CountAgreement TubeDensityArea.

From Federer Require Import PushforwardMeasurableSets.
From OpenAI2026aer Require Import WeightedImage DensityComparison.
From Federer Require Import MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureFiniteUpperApproximant PartialExtendedOrderLoci.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ProjectedFinite.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable S : set X.
Variable U : set X.
Variable k : R.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation F := (fun z : L => p (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.

Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (mn : (m <= n)%N).

Variable Xi : E -> J.
Variable D : E -> H.
Variable curved : bool.
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (flat : curved = false -> forall y, S y -> forall u v, Xi y u v = 0).
Variable V : set L -> \bar R.
Hypotheses (integral : is_local_integral_varifold V)
  (proper : @aer_proper_on_support R n m U V p S).
Variable B : set X.
Hypotheses (compactB : compact B) (bs : B `<=` S).
Variable P : E -> H.
Hypothesis smooth : is_norm_class_one_field N N U p P.
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation e := (aer_tube_tilt tube).
Local Notation l := (@aer_tube_weight R n m S U Xi D curved).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation nu := (measure_pushforward p (@local_varifold_weight R n m U V)).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).

(** Source for [aer_projected_count_integral]: blueprint lt:jacobian,
    item:lt:jac:compare. Apply the set comparison on the compact
    patch itself. *)
Lemma aer_projected_count_integral :
  exists b : R, is_measure_subset_integral Ha B
    (partial_function_total (fun y => (count y : extended_real_line R))) b%:E.
Proof.
have bb := closed_borel_set (compact_closed (@metric_hausdorff R X) compactB).
have cmp := (aer_density_comparison tube high mn tensor dh flat integral proper
  compactB bs smooth).1 B bb (@subset_refl X B).
destruct cmp as [a [b [d [t [_ bi _ _ _]]]]].
by exists b.
Qed.

(** Source for [aer_projected_count_finite]: blueprint eq:lt:count-exception
    and Federer 2.4.3(4), p. 82. The exceptional set where the
    count is infinite is null for reference area. *)
Lemma aer_projected_count_finite :
  measure_almost_everywhere Ha [set y | B y -> (count y < +oo)%E].
Proof.
have [b bi] := aer_projected_count_integral.
have mh := @hausdorff_measure_is_measure R X m.
have val := measure_upper_integral_unique (measure_upper_integral_specification Ha _) bi.2.1.
have finite : (measure_upper_integral Ha (partial_function_zero_extension 0%E B
    (partial_function_total (fun y => (count y : extended_real_line R)))) < +oo)%E
    by rewrite val ltry.
have fin := finite_upper_integral_below_infinity_almost mh finite.
apply: (measure_almost_everywhere_mono mh _ fin)=> y [r [gr hr]] by'.
rewrite partial_function_zero_extension_on // in gr.
by change (count y = r) in gr; rewrite gr.
Qed.

(** Source for [aer_projected_count_value]: blueprint eq:lt:count-exception.
    The value at a finite fibre is a natural number. *)
Lemma aer_projected_count_value :
  measure_almost_everywhere Ha [set y | B y -> count y = (fine (count y))%:E].
Proof.
have mh := @hausdorff_measure_is_measure R X m.
apply: (measure_almost_everywhere_mono mh _ aer_projected_count_finite)=> y below by'.
by have [j eq] := (aer_density_count_integer (below by')).2; rewrite eq.
Qed.
End ProjectedFinite.
