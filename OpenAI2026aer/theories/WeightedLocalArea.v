(** OpenAI (2026), Lemma 2.7. The area formula with a
    nonnegative Borel multiplier on the spatial domain. *)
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
From Federer Require Import TotalNonnegativeExtendedScaleIntegral RealMetricBackground.
From OpenAI2026aer Require Import BinaryRemainder BinarySets FibreEntries DensityEntries
  FibreSeries DensityCutArea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section WeightedLocalArea.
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
Variable u : X -> real_line_metric R.
Local Notation Nu := (@aer_density_weighted_count R n m U V p D u).

(** Source for [aer_weighted_local_area]: blueprint lt:jacobian,
    eq:lt:jac:area and lt:config, eq:lt:multiplier-oscillation.
    Integrate the binary expansion against the varifold and
    against the counting measures on the fibres. *)
Theorem aer_weighted_local_area :
  is_borel_function u -> (forall x, (0 <= u x <= 1)%R) ->
  exists a,
    int V (fun z : L => ((u (loc z))%:E * w (inc z) : line)) a /\
    int H (fun y => (g y * Nu y : line)) a.
Proof.
move=> bu unit; have [C [bc series]] := aer_binary_sets bu unit.
pose r j := (aer_binary_step R j)%:E.
have rn j : 0 <= r j by rewrite lee_fin ltW //; exact: aer_binary_step_positive.
have [a integral] := choice (fun j => aer_density_cut_area mn op var sheets smooth
  bw w0 g0 formula (bc j)).
have mh := @hausdorff_measure_is_measure R X m.
pose F j (z : L) := if loc z \in C j then w (inc z) else 0.
pose G j y := nonnegative_sum (fibre y) (fun x => if x \in C j then d x else 0).
have fn j z : 0 <= F j z by rewrite /F; case: ifP=> // _; exact: w0.
have gn j y : 0 <= G j y := nonnegative_sum_nonnegative _ _.
exists (nonnegative_sum [set: nat] (fun j => r j * a j)); split.
- have eq : (fun z : L => ((u (loc z))%:E * w (inc z) : line)) =
      (fun z => nonnegative_sum [set: nat] (fun j => r j * F j z)).
    apply: funext=> z; exact: esym (aer_weight_digit rn series (loc z) (w0 _)).
  rewrite eq.
  apply: (@total_nonnegative_series_integral R L V var.1
    (fun j z => (r j * F j z : line))).
  + exact: (fun j z => mule_ge0 (rn j) (fn j z)).
  move=> j; exact (@total_nonnegative_extended_scale_integral R L V var.1
    (F j) (a j) (r j) (fn j) (integral j).1 (rn j)).
have eq : (fun y => (g y * Nu y : line)) =
    (fun y => nonnegative_sum [set: nat] (fun j => r j * (g y * G j y))).
  apply: funext=> y.
  have dn x : fibre y x -> 0 <= d x.
    move=> [_ wx]; have [q [_ e]] := aer_counted_value wx.
    by rewrite e lee_fin ler0n.
  rewrite /aer_density_weighted_count -(aer_weighted_series rn series dn)
    -nonnegative_sum_extended_scale //.
  - by apply: nonnegative_sum_ext=> j _; rewrite muleCA.
  by move=> j _; exact (mule_ge0 (rn j) (gn j y)).
rewrite eq.
apply: (@total_nonnegative_series_integral R X H mh
  (fun j y => (r j * (g y * G j y) : line))).
- exact: (fun j y => mule_ge0 (rn j) (mule_ge0 (g0 y) (gn j y))).
move=> j; exact (@total_nonnegative_extended_scale_integral R X H mh
  (fun y => g y * G j y) (a j) (r j) (fun y => mule_ge0 (g0 y) (gn j y))
  (integral j).2 (rn j)).
Qed.
End WeightedLocalArea.
