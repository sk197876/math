(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Identification of the constant by the density on a rectifiable patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness RealNormUP NormMetric TangentConeUP EuclideanSubmanifoldUP
  NormCoordinateSystemUP NormRegularity NormClassOneUP NormDifferentialUP FiniteCoordinates
  InnerNormTopologyAdapters EuclideanClosedSupportTubeNorm EuclideanDistributionMeasureContext
  EuclideanHomOperator EuclideanLinearJacobian HomInner NormRegularityOperations
  ContinuousOperatorUP EuclideanLebesgueDimensions HomInnerCoordinates
  HausdorffMeasure HausdorffClosedCoverAgreement BorelFamilyBasic
  PartialFunctionUP PartialFunctionBasic MetricSubsetBackground RealMetricBackground
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureScaleIntegral
  MeasureNullModification MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelRegularMeasureUP TopologicalBorel MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalWeightRegularity
  AllardCompactnessStatement AllardLocalFirstVariation AllardBesicovitchMeasures
  AllardFiniteTangentProjector AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import ChartCoordinates ChartIntegral CoordinateGradient
  ContainedWeight ChartConstancy ChartPatch.
From Federer Require Import NormOpenPreimage CompactLipschitzImageOrientation
  MeasureRectifiableSubset RectifiableSetUP EuclideanHausdorffLebesgue
  ClassOneDomainNullImage MetricDensities CurrentTangentDensityScale
  MeasureSupportLaws MeasureSupportUP.
From Allard Require Import AllardRectifiableVarifolds AllardRectifiableDensity AllardLocalIntegralDensity
  AllardLocalVarifoldRestriction AllardSetVarifold.
From OpenAI2026aer Require Import ContainedMinimality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PatchMultiplicity.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation H := (@hausdorff_measure R X m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Hypotheses (mn : (m <= n)%N) (ou : open U) (integral : is_local_integral_varifold V).
Variables (W M : set X) (p : X).
Hypotheses (ow : open W) (wu : W `<=` U) (pw : W p) (sp : measure_support mu p)
  (rect : @is_locally_rectifiable_set R n m M).
Variable c : R.
Hypotheses (c0 : 0 <= c)
  (mass : forall Z, Z `<=` W -> mu Z = (c%:E * H (M `&` Z))%E).

(** Source for [aer_patch_multiplicity]: blueprint ce:constancy,
    last paragraph, and Allard (1972), 3.5(1)(c), p. 432. Use a
    point of unit density of the patch at which the weight has
    positive integer density. *)
Theorem aer_patch_multiplicity : exists q : nat, (0 < q)%N /\ c = q%:R.
Proof.
have mm := allard_local_weight_is_measure integral.1.
have pos := (measure_support_positive_neighborhood mm
  (measure_support_specification mu) p).1 sp W ow pw.
have cp : 0 < c.
  rewrite lt_neqAle eq_sym c0 andbT; apply/eqP=> eqn.
  by rewrite (@mass W (@subset_refl X W)) eqn mul0e ltxx in pos.
pose bad := [set x : X | ~ partial_function_graph (@metric_density R X m (measure_restrict H M)) x
    (if `[<M x>] then 1%E else 0%E)].
have null : H bad = 0%E := locally_rectifiable_density_ae rect.
have none : mu (W `&` bad) = 0%E.
  have hm := @hausdorff_measure_is_measure R X m.
  rewrite (@mass _ (@subIsetl X W bad)).
  have sub : M `&` (W `&` bad) `<=` bad by move=> y [_ [_ hy]].
  by rewrite (measure_null_subset hm sub null) mule0.
have outside : mu (W `\` M) = 0%E.
  have sub : W `\` M `<=` W by move=> y [].
  have disjoint : M `&` (W `\` M) = set0.
    by apply/seteqP; split=> // y [my [_ out]]; exact: out my.
  by rewrite (@mass _ sub) disjoint (measure_empty (@hausdorff_measure_is_measure R X m)) mule0.
have integer := allard_local_3_5_1_c ou integral.
apply: contrapT=> fail.
suff empty : mu W = 0%E by rewrite empty ltxx in pos.
apply: (measure_null_subset mm _ (measure_null_union mm (measure_null_union mm none outside) integer)).
move=> x wx; apply: contrapT=> good.
have mx : M x by apply: contrapT=> nx; apply: good; left; right.
have unit : partial_function_graph (@metric_density R X m (measure_restrict H M)) x
    (if `[<M x>] then 1%E else 0%E).
  by apply: contrapT=> bx; apply: good; left; left.
rewrite (asboolT mx) in unit.
have d := current_tangent_metric_density_scale cp unit.
rewrite mule1 in d.
have same Z (zw : Z `<=` W) : mu Z = measure_scale c (measure_restrict H M) Z := @mass Z zw.
have val := (allard_density_local_agreement m ow wx same _).2 d.
apply: good; right; move=> [q [q0 dens]]; apply: fail; exists q; split=> //.
exact: (EFin_inj (partial_function_single_valued val dens)).
Qed.

(** Source for [aer_patch_support]: blueprint ce:constancy.
    Every point of the patch belongs to the support of the weight. *)
Lemma aer_patch_support :
  M `<=` W -> (forall G0 y, open G0 -> G0 y -> M y -> (0 < H (M `&` G0))%E) ->
  M `<=` measure_support mu.
Proof.
move=> mw positive y my.
have [q [q0 eqn]] := aer_patch_multiplicity.
have cp : (0 < c%:E)%E by rewrite eqn lte_fin ltr0n.
have mm := allard_local_weight_is_measure integral.1.
apply/(measure_support_positive_neighborhood mm (measure_support_specification mu) y).2.
move=> G0 og gy.
apply: (lt_le_trans _ (measure_mono mm (@subIsetr X W G0))).
rewrite (@mass _ (@subIsetl X W G0)).
exact: (mule_gt0 cp (positive _ y (openI ow og) (conj (mw _ my) gy) my)).
Qed.
End PatchMultiplicity.
