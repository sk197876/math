(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    The image of the part of a sheet on which the Jacobian vanishes. *)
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
From OpenAI2026aer Require Import CarrierArea LocalArea FibreCount SheetDensity.
From Federer Require Import RectifiableZeroJacobianImage FiniteMeasureRectifiableImages
  FiniteHausdorffMeasurableImage NonnegativePartialRealExtension PartialFunctionExtensionUP
  ClassOneCompactGlobalLipschitzRepresentative CurrentMapDifferential CurrentClassOneCompactPlateau
  SmoothCompactSet EuclideanClosedSupportTubeNorm LipschitzUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section SheetCriticalImage.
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
Variables (p : X -> X) (D : X -> Hom E E).
Local Notation J x T := (euclidean_linear_jacobian m (hom_comp (D x)
  (set_val (T : G) : Hom E E))).
Hypothesis smooth : is_norm_class_one_field N N U p D.

(** Source for [aer_sheet_zero_jacobian]: blueprint lt:jacobian,
    eq:lt:jac:area on the sets with zero Jacobian. Apply Federer
    (1969), 3.2.22(3), p. 258, with equal dimensions. *)
Theorem aer_sheet_zero_jacobian (C B : set X) :
  compact C -> C `<=` U -> B `<=` C ->
  is_measure_m_rectifiable H m B -> measure_measurable H B ->
  H (p @` [set x | B x /\ exists T, partial_function_graph
    (tangent (measure_restrict H B)) x T /\ J x T = 0%R]) = 0.
Proof.
move=> cc cu bc rect meas.
pose K := @Build_smooth_compact_set R E N GN U C cu
  ((inner_norm_compact_topology_iff hB C).1 cc).
have op x (ux : U x) := norm_differential_interior (norm_class_one_differential smooth ux).
have [F [O [_ [co [_ [lip [cf [agree diff]]]]]]]] :=
  @class_one_compact_global_lipschitz_representative R n n U op K p (ex_intro _ D smooth).
have lb : is_metric_lipschitz B (F : X -> X).
  have [M [m0 [weak bound]]] := lip.
  by exists M; split=> //; split=> // x y _ _; exact: (@bound x y I I).
have image := hausdorff_measure_rectifiable_lipschitz_image lb rect.
have mi := @finite_hausdorff_lipschitz_measurable_image R n n m F B lip meas rect.2.
pose f := partial_function_source_restrict B (partial_function_total F).
pose jac := measure_approximate_jacobian (measure_restrict H B) m m f.
have [j [j0 ext]] := @nonnegative_partial_real_extension R E jac
  (fun x v h => measure_approximate_jacobian_nonnegative h).
have null := @rectifiable_zero_intrinsic_jacobian_image_null R m n n B (F @` B)
  F j rect meas image mi lip (fun x hx => imageP F hx) j0 ext.
apply: (measure_null_subset (@hausdorff_measure_is_measure R X m) _ null).
move=> y [x [bx [T [tx zero]]] <-].
have ox := co x (bc x bx).
exists x; last exact: (agree x ox).
split=> //.
have df a (ha : setT a) := @current_class_one_map_differential_actual R n n setT F cf a ha.
have value := @aer_tangent_jacobian R n m setT B F _ (subsetT B) df x T bx tx.
rewrite (ext x _ value) (diff x ox).
by rewrite (current_map_differential_unique (norm_class_one_differential smooth (cu x (bc x bx)))).
Qed.
End SheetCriticalImage.
