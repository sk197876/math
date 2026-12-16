(** OpenAI (2026), Lemma 2.7. Restrict a test to an arbitrary
    Borel subset of the spatial domain before projecting it. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction PartialMappingMultiplicity
  HausdorffMeasure MeasureRestriction MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP ExtendedRealOrderTopology CoveringFamilyUP LipschitzUP BorelFunctionUP
  BorelFunctionBasic MeasurableGraphEquivalence PartialFunctionPrecomposition
  MeasurableFunctionUP RectifiableSetUP MeasureRectifiableSubset
  BVCurveMeasurable NonnegativeSum NonnegativeSumExtendedScale NonnegativeSumSupport
  RadonBorelRegularity RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds.
From Federer Require Import SetSequenceDisjointification MeasureSequencePrefixes
  MeasureDisjointIntersectionSum MeasurePushforward PushforwardMeasurableFunctions
  BorelRegularMeasureUP TopologicalBorel MetricSubsetBackground
  MeasureFiniteClosure MeasureCountableClosure MeasureIntegralBounds.
From Allard Require Import AllardLocalVarifoldOpenRestriction.
From Federer Require Import HausdorffClosedCoverAgreement RestrictedFunctionMeasurability
  NonnegativeSumProduct CountingMeasure.
From OpenAI2026aer Require Import FibreCount.

From Federer Require Import EuclideanLinearJacobian InnerClassOneCompactLipschitz
  PushforwardIntegral TotalNonnegativeSeriesIntegral.
From Allard Require Import AllardRectifiableVarifolds AllardSetVarifold AllardCompactnessStatement
  AllardLocalIntegralCut AllardRectifiableSeriesIntegral.
From OpenAI2026aer Require Import SeriesArea AreaPartition.
From OpenAI2026aer Require Import LocalArea.
From Federer Require Import BorelFamilyBasic.
From Federer Require Import MetricDensities NonnegativeSumRestriction
  MeasureIntegralAlmostEquality RestrictedIntegralIdentity PartialZeroExtension.
From OpenAI2026aer Require Import DensityCount CutAgreement CutArea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section DensityCutArea.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation cut := (@allard_local_base_cut R n m U V).
Local Notation W := (@allard_local_to_ambient R n m U V).
Variables (A : nat -> set X) (c : nat -> nat).
Local Notation S i := (@set_varifold R n m (A i)).

Variables (p : X -> X) (D : X -> Hom E E).
Local Notation J x T := (euclidean_linear_jacobian m (hom_comp (D x) (set_val (T : G) : Hom E E))).
Local Notation count := (@aer_fibre_count R X X p A c).
Hypotheses (mn : (m <= n)%N) (op : open U)
  (var : allard_local_varifold V)
  (sheets : aer_sheets V A c)
  (smooth : is_norm_class_one_field N N U p D).
Variables (g : X -> \bar R) (w : GB -> extended_real_line R).
Hypotheses (bw : is_borel_function w)
  (w0 : forall z, 0 <= w z) (g0 : forall y, 0 <= g y)
  (formula : forall x T, U x -> w (x,T) = g (p x) * (J x T)%:E).
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation d := (@upper_metric_density R X m mu).
Local Notation W0 := (@aer_counted_points R n m U V D).
Local Notation fibre y := ([set x | p x = y] `&` W0).
Local Notation loc z := (pt (inc z)).
Local Notation line := (extended_real_line R).
Local Notation int mu F b := (is_measure_integral mu (partial_function_total F) b).

(** Source for [aer_density_cut_area]: blueprint lt:jacobian,
    eq:lt:jac:area and lt:config. Place the characteristic
    function inside the sum over the actual spatial fibre. *)
Theorem aer_density_cut_area (C : set X) :
  borel_set C ->
  exists a,
    int V (fun z : L => (if loc z \in C then w (inc z) else 0 : line)) a /\
    int H (fun y => (g y * nonnegative_sum (fibre y)
      (fun x => if x \in C then d x else 0) : line)) a.
Proof.
move=> bc.
have [a [left right]] := aer_cut_area mn op var sheets smooth bw w0 g0 formula bc.
exists a; split; last first.
  have mh := @hausdorff_measure_is_measure R X m.
  have ae := aer_cut_agreement op var sheets smooth.
  apply: (measure_integral_almost_equal mh right).
  apply: (measure_almost_everywhere_mono mh _ ae)=> y agree.
  exists (g y * @aer_fibre_count R X X p (fun i => A i `&` C) c y); split=> //.
  by rewrite /= nonnegative_sum_restrict -setIA (agree C).
pose Y := (inc @^-1` (pt @^-1` C)).
have incl : continuous inc := @metric_subset_inclusion_continuous R GB (pt @^-1` U).
have cp : is_borel_function (pt \o inc) :=
  borel_function_composition (continuous_borel_function incl)
    (continuous_borel_function (@grassmann_bundle_point_continuous R n m)).
have my : measure_measurable V Y :=
  borel_regular_borel_measurable var.1 (radon_borel_regular var.1 var.2)
    (borel_function_preimage cp bc).
have cutint := (@measure_pushforward_integral_iff R L GB (measure_restrict V Y)
  (measure_restrict_is_measure var.1 _) inc (partial_function_total w)
  (measurable_function_for_restricted_measure var.1 _ (aer_bundle_borel_integrand var bw)) a).2 left.
have full := (restricted_integral_zero_extension_iff var.1 _ _ my).1 cutint.
apply: (measure_integral_almost_equal var.1 full).
apply: (measure_almost_everywhere_mono var.1 _ (measure_almost_everywhere_true var.1))=> z _.
case: (boolP (loc z \in C))=> hz.
- exists (w (inc z)); split; last by rewrite /= hz.
  by rewrite (partial_function_zero_extension_on _ _ _ (set_mem hz : Y z)).
exists 0; split; last by rewrite /= (negbTE hz).
have out : ~ Y z by move=> yz; exact (negP hz (mem_set yz)).
by rewrite partial_function_zero_extension_off.
Qed.
End DensityCutArea.
