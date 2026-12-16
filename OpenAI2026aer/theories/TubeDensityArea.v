(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    Area formula for the nearest point projection with multiplicity N. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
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
From OpenAI2026aer Require Import CarrierArea LocalArea FibreCount SheetDensity SheetCriticalImage DensityCount CountAgreement DensityArea.
From Federer Require Import MeasurableAlmostModification MeasurableFunctionUP MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral PartialZeroExtension SubmanifoldBorel
  EuclideanSubmanifoldUP BorelFamilyBasic RestrictedFunctionMeasurability.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube TubeArea BorelJacobian CountIntegral
  FiniteCount ProjectionMass.
From Federer Require Import NonnegativeSumRestriction.
From mathcomp Require Import finmap.
From Federer Require Import NonnegativeSumCountable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section TubeDensityArea.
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
Variables (S : set X) (k : R).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation mh := (@hausdorff_measure_is_measure R X m).
Local Notation line := (extended_real_line R).
Local Notation proj z := (p (pt (inc z))).
Local Notation jac D z := (image_bundle_jacobian D (inc z)).
Local Notation count D := (@aer_density_count R n m U V p D).
Hypotheses (mn : (m <= n)%N) (tube : @aer_nearest_tube R n m S U k)
  (integral : is_local_integral_varifold V)
  (proper : @aer_proper_on_support R n m U V p S).

(** Source for [aer_tube_density_area]: OpenAI (2026), Lemma 2.3(3),
    blueprint lt:jacobian, item:lt:jac:count. On almost every
    fibre the set of counted points is finite. *)
Theorem aer_tube_density_area :
  exists D : X -> Hom E E,
    [/\ is_norm_class_one_field N N U p D,
      (forall y, count D y = +oo \/ exists q : nat, count D y = (q%:R)%:E),
      is_measure_measurable_function (measure_restrict H S)
        (partial_function_total (fun y => (count D y : line))),
      measure_almost_everywhere_on H S [set y | count D y < +oo] &
      forall g : X -> line, (forall O, open O -> borel_set (S `&` (g @^-1` O))) ->
        (forall y, S y -> 0 <= g y) ->
        exists a, is_measure_integral V (partial_function_total
          (fun z : L => (g (proj z) * (jac D z)%:E : line))) a /\
          is_measure_subset_integral H S (partial_function_total
            (fun y => (g y * count D y : line))) a ].
Proof.
have [D [A [c [smooth sheets _ natural _]]]] :=
  @aer_tube_area R n m U V S k mn tube integral proper.
have op := aer_tube_open tube.
exists D; split=> //.
- move=> y; case: (ltP (count D y) +oo)=> finite.
  + right; exact: (aer_density_count_integer finite).2.
  by left; apply/le_anti/andP; rewrite leey.
- apply: (measurable_function_for_restricted_measure mh).
  exact: (aer_density_count_measurable op integral.1 sheets smooth mn).
- have both := measure_almost_everywhere_and mh natural
    (aer_count_agreement op integral.1 sheets smooth).
  apply: (measure_null_subset mh _ both)=> y [_ fail] [[q hq] agree].
  by apply: fail; rewrite /= agree hq ltry.
move=> g rel g0.
exact: (aer_density_base_area op integral.1 sheets smooth mn
  (euclidean_submanifold_borel (aer_tube_manifold tube))
  (@aer_tube_range _ _ _ _ _ _ tube) rel g0).
Qed.
End TubeDensityArea.
