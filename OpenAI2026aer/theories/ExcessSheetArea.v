(** OpenAI (2026), Lemma 5.1. Area formula on a Borel patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity NormMetric
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction PartialFunctionPrecomposition
  HausdorffMeasure HausdorffClosedCoverAgreement MeasureUP MeasureIntegralUP ExtendedRealOrderTopology MeasureRestriction
  BorelFunctionUP BorelFunctionBasic TopologicalBorel MetricSubsetBackground
  MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureNullModification MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP NonnegativeSum NonnegativeSumSupport
  MeasureApproximateTangentUP MeasureApproximateJacobian EuclideanLinearJacobian
  MetricDensities RectifiableSetUP MeasureRectifiableSubset EuclideanDistributionMeasureContext
  AdmissibleDeformationRectifiableLocal ClassOneDomainNullImage.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardRectifiableVarifolds
  AllardSetVarifold AllardRectifiableSum AllardRectifiableSeries AllardRectifiableDensity
  AllardRectifiableTangent AllardIntegralDensity AllardLocalVarifoldRestriction
  AllardLocalIntegralCut AllardCompactnessStatement AllardLocalIntegralDensity
  AllardLocalVarifoldOpenRestriction AllardRadialSmoothLocalisation AllardImageVarifoldMaps.
From OpenAI2026aer Require Import CarrierArea LocalArea FibreCount SheetDensity SheetCriticalImage DensityCount CountAgreement.
From Federer Require Import MeasurableAlmostModification MeasurableFunctionUP MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral PartialZeroExtension SubmanifoldBorel
  EuclideanSubmanifoldUP BorelFamilyBasic RestrictedFunctionMeasurability.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube TubeArea BorelJacobian CountIntegral
  FiniteCount ProjectionMass.
From Federer Require Import NonnegativeSumRestriction.
From mathcomp Require Import finmap.
From Federer Require Import NonnegativeSumCountable CharacteristicFunctionUP
  CharacteristicFunctionSealed CharacteristicBorel MeasurableRealEmbedding
  MeasureIntegralUniqueness SummableRealFunctionUP.
From OpenAI2026aer Require Import DensityArea ExcessCount.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section ExcessSheetArea.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation tangent := (@approximate_tangent_plane R n m).
Local Notation density := (@metric_density R X m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Variables (A : nat -> set X) (c : nat -> nat).
Local Notation k := (fun i => ((c i)%:R : R)).
Local Notation th := (@rectifiable_sum_density R n (fun i => (c i)%:R) A).
Hypotheses (op : open U) (var : allard_local_varifold V) (sheets : aer_sheets V A c).
Variables (p : X -> X) (D : X -> Hom E E).
Hypothesis smooth : is_norm_class_one_field N N U p D.
Local Notation J x T := (euclidean_linear_jacobian m (hom_comp (D x)
  (set_val (T : G) : Hom E E))).
Local Notation W := (@aer_counted_points R n m U V D).
Local Notation d := (@upper_metric_density R X m mu).
Local Notation count := (@aer_density_count R n m U V p D).
Local Notation series := (@aer_fibre_count R X X p A c).
Local Notation mh := (@hausdorff_measure_is_measure R X m).
Local Notation line := (extended_real_line R).
Local Notation proj z := (p (pt (inc z))).
Local Notation jac z := (image_bundle_jacobian D (inc z)).
Hypothesis mn : (m <= n)%N.

Local Notation counted B u := (is_measure_subset_integral H B
  (partial_function_total (fun y => (count y : line))) u).

(** Source for [aer_excess_sheet_area]: blueprint ex:bottom.
    Identify the integrated count with the Jacobian integral
    on the bundle, with the same characteristic function. *)
Theorem aer_excess_sheet_area (B : set X) (v : R) :
    borel_set B -> counted B v%:E ->
    is_measure_integral V (real_total_integrand
      (fun z : L => (@CharacteristicFunction.value R X B (proj z) * jac z)%R)) v%:E.
Proof.
move=> bb val.
pose chi := @CharacteristicFunction.value R X B.
have law := @CharacteristicFunction.laws R X B.
pose g := fun y => ((chi y)%:E : line).
have bg : is_borel_function g :=
  borel_function_composition ((@borel_iff_characteristic_borel R X B).1 bb)
    (continuous_borel_function (@real_extended_embedding_continuous R)).
have g0 y : 0 <= g y.
  rewrite /g lee_fin /chi; case: (pselect (B y))=> hy.
  - by rewrite (characteristic_on_set law hy) ler01.
  by rewrite (characteristic_off_set law hy).
have [a [source target]] := aer_density_area op var sheets smooth mn bg g0.
have alt : counted B a.
  apply: (@measure_integral_graph_equivalent R X H _ _ _ _ target)=> y t.
  case: (pselect (B y))=> by0.
  - by rewrite (partial_function_zero_extension_on _ _ _ by0)
      /= /g /chi (characteristic_on_set law by0) mul1e.
  by rewrite (partial_function_zero_extension_off _ _ _ by0)
    /= /g /chi (characteristic_off_set law by0) mul0e.
rewrite -(measure_integral_unique alt val).
apply: (@measure_integral_graph_equivalent R L V _ _ _ _ source)=> z t.
by rewrite real_total_integrand_graph /g /chi EFinM.
Qed.

(** Source for [aer_excess_sheet_count]: blueprint ex:bottom.
    A count above q costs at least one full extra entry.
    Consequently the exceptional Borel set can be chosen
    uniformly for all later test functions. *)
Theorem aer_excess_sheet_count (K : set X) (q : nat) :
    borel_set K -> H K < +oo -> (0 < q)%N ->
    exists S, [ /\ borel_set S, S `<=` K,
      forall B u, borel_set B -> B `<=` S -> counted B u ->
        q.+1%:R%:E * H B <= u &
      forall B u, borel_set B -> B `<=` K `\` S -> counted B u ->
        u <= q%:R%:E * H B ].
Proof.
move=> bk fk qp.
have mc := aer_density_count_measurable op var sheets smooth mn.
apply: (@aer_excess_count_exception R X H K q (fun y => count y)
  mh (@hausdorff_measure_borel_regular R X m) bk fk qp mc)=> y.
case: (ltP (count y) +oo)=> fin.
- have [j eqn] := (aer_density_count_integer fin).2.
  by rewrite /= eqn lte_fin lee_fin ltr_nat ler_nat.
move=> _; exact (le_trans (leey _) fin).
Qed.
End ExcessSheetArea.
