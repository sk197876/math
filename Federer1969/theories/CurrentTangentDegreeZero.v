(** Federer (1969), 4.3.17(1), p. 457. A locally rectifiable
    zero-current is a signed integer point current near every
    point of its positive-density set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import
  GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness CurrentSpaces CurrentSupportGeometry
  CurrentDirac LocallyRectifiableZeroPoint
  DiracCurrentBounds CurrentDiracRadonRepresentation
  CurrentIntegrationCriterion CurrentRepresentableLinear
  CurrentOrientationSealed CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws EuclideanFullDomainMeasure
  IntegralCurrentClassesUP PartialFunctionUP MeasureUP MeasureBasic
  MeasureAlmostBasic MeasureScaleIntegral PointMassMeasure
  PositiveRadiusLimitCongruence MetricDensities MeasureAlmostUP
  CurrentTangentStatement CurrentTangentDataGerm CurrentTangentDirac
  CurrentTangentDiracData CurrentTangentLocalPassage CurrentTangentLocalMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentDegreeZero.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull 0%N).
Local Notation spt := (@current_support R h2 n Full hFull 0%N).
Local Notation delta := (@dirac_current R h2 n Full hFull).
Local Notation Rep := (@is_integration_representable_current R h2 n 0%N Full
  hFull).
Local Notation G T hT := (@CurrentOpenAmbientVariation.value
  R h2 n 0%N Full hFull T hT).
Variable b : X.

(** Source for [federer_4_3_17_1_degree_zero]:
    The literal degree-zero conclusion, pointwise on the positive-density
    set since its Hausdorff measure is counting. This supports Federer
    4.3.17(1), pp. 457–458. *)
Theorem federer_4_3_17_1_degree_zero (T : C) (hT : Rep T) :
  @is_locally_rectifiable_current R h2 n Full hFull 0%N T ->
  (0 < @upper_metric_density R XT 0%N (G T hT) b)%E ->
  @current_has_original_tangent_limit R h2 n 0%N T hT b.
Proof.
move=> hLocal hE.
have [W [k [_ [hb [_ hGerm]]]]] :=
  @locally_rectifiable_zero_near_dirac R h2 n Full hFull T b Full hLocal
    (@openT XT) Logic.I (@subset_refl X Full).
pose c : R := k%:~R.
pose Q := c *: delta b.
have hQ0 := @current_dirac_representable R h2 n Full hFull b Logic.I.
have hQ : Rep Q.
  have h := @represented_current_linear R h2 n 0%N Full hFull c
    (delta b) 0 hQ0 (@represented_current_zero R h2 n 0%N Full hFull).
  by move: h; rewrite addr0.
have hTQ : ~ spt (T - Q) b by move=> hx; exact: (hGerm b hx).2 hb.
have [eU _ _] := @current_tangent_germ_density_data R h2 n 0%N
  T Q hT hQ b hTQ.
have hc : c != 0.
  by move: hE; rewrite eU
    (@current_tangent_scaled_dirac_upper_density R h2 n b c hQ)
    lte_fin normr_gt0.
have hd : 0 < `|c| by rewrite normr_gt0.
pose O := [set x : XT | exists v, partial_function_graph
  (@CurrentOrientation.value R h2 n 0%N Full hFull T hT)
  (@euclidean_full_domain_point R n x) v].
have hO := @current_tangent_original_orientation_ambient R h2 n 0%N T hT.
have hAt : O b.
  apply: contrapT => hNot.
  have hB : [set b] `<=` ~` O by move=> x ->.
  have hNull := @measure_null_subset R XT (G T hT)
    (@current_open_ambient_variation_measure R h2 n 0%N Full hFull T hT)
    [set b] (~` O) hB hO.
  have hSpt : [set b] `<=` ~` spt (T-Q) by move=> x ->.
  have e := @current_tangent_germ_variation R h2 n 0%N hFull T Q hT hQ
    [set b] hSpt.
  rewrite -e (@current_tangent_scaled_dirac_variation R h2 n b c hQ)
    /measure_scale point_mass_in ?mule1 in hNull; last reflexivity.
  by move: hd; rewrite -lte_fin hNull ltxx.
have [v hv] := hAt.
apply: (@current_tangent_pass_to_germ R h2 n 0%N T Q hT hQ b hTQ v hv).
exact: (@current_tangent_scaled_dirac_limit R h2 n b c hQ hc).
Qed.
End CurrentTangentDegreeZero.
