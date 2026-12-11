(** Federer (1969), 4.3.17(1), p. 457. The actual tangent
    action for a positively weighted oriented manifold patch
    follows from its unit field and the exact density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import
  GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness InnerOwnNormTopology TangentConeUP MetricDensities
  RectifiableSetUP HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureScaleIntegral MeasurePushforward MeasureRestriction
  PartialFunctionUP MeasureApproximateTangentUP CurrentSpaces CurrentDomain
  CurrentCoefficientNorms EuclideanFullDomainMeasure
  CurrentIntegrationCriterion CurrentOrientationSealed CurrentDensityAction
  CurrentDensityArithmetic CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentScaledVariationAndOrientation
  EuclideanSubmanifoldUP SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldPositiveOriginalOrientation
  CurrentTangentDensityScale CurrentTangentSubmanifoldData
  CurrentTangentStatement CurrentTangentLocalFlat CurrentTangentIntegerScale
  CurrentTangentRescaling.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentWeightedSubmanifold.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m Full
  hFull).
Local Notation G T hT := (@CurrentOpenAmbientVariation.value
  R h2 n m Full hFull T hT).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation HN := (@hausdorff_measure R XT m).
Local Notation V :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variable zeta : BT -> V.
Variable T : C.
Hypothesis hT : Rep T.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Hypothesis hZ : @is_submanifold_orienting_field R h2 n m B zeta.
Hypothesis hA : @is_submanifold_orientation_current R h2 n m Full hFull B zeta
  T.
Variable q : nat.
Hypothesis hq : (0 < q)%N.
Local Notation c := ((q%:R) : R).
Hypothesis hQ : Rep (c *: T).

(** Source for [current_tangent_weighted_submanifold_almost]:
    The original positive multiplicity scales the limiting current and its
    density, while preserving the original metric tangent cone and
    orientation on the manifold patch. This supports Federer 4.3.17(1), pp.
    457–458. *)
Theorem current_tangent_weighted_submanifold_almost :
  is_measure_m_rectifiable H m B -> measure_measurable H B ->
  (forall b : BT, exists P : C,
    @is_current_density_action R h2 n m
      (measure_restrict H (norm_tangent_cone NX B (set_val b)))
      (fun _ => zeta b) P /\
    @is_current_local_flat_limit_at_infinity R h2 n m
      (fun r hr => @current_tangent_rescale R h2 n m (set_val b) r hr T) P) ->
  measure_almost_everywhere_on H B (@current_has_original_tangent_limit
    R h2 n m (c *: T) hQ).
Proof.
move=> hRect hMeas hModels.
have [e hGood] := @current_tangent_submanifold_data R h2 n m B zeta T
  hT hB hZ hA hRect hMeas.
have hc : 0 < c by rewrite ltr0n.
have heQ : G (c *: T) hQ = measure_scale c (G T hT).
  rewrite !current_open_ambient_variation_actual
    (@current_scaled_variation R h2 n m Full hFull T hT c hQ)
    (ger0_norm (ltW hc)).
  by apply: funext=> A; rewrite /measure_scale /measure_pushforward.
have hFin : (HN B < +oo)%E by rewrite inner_own_norm_hausdorff; exact hRect.2.
have hH := @hausdorff_measure_is_measure R IT m.
apply: (measure_null_subset hH _ hGood)=> x [hx hNot].
apply: contrapT => hFail; apply: hNot.
have [hD hCone] :
    partial_function_graph (@metric_density R XT m (G T hT)) x 1%E /\
    measure_approximate_tangent_cone hNX (G T hT) m x =
      norm_tangent_cone NX B x.
  apply: contrapT => hBad; apply: hFail; split; first exact hx.
  by move=> [hD [hCone _]]; apply: hBad.
pose b : BT := exist _ x (mem_set hx).
have [P [hAct hL]] := hModels b.
have hDx := @current_tangent_metric_density_scale R XT m (G T hT) x c
  1%E hc hD.
rewrite mule1 in hDx.
have hOr := @submanifold_positive_original_orientation_at_point R h2 n m Full
  hFull B (subsetT _) hB hFin zeta hZ T hA c hc (c *: T) hQ erefl b
  (@euclidean_full_domain_point R n x) erefl.
exists c,(zeta b),(c *: P); split; first exact hc.
split; first by rewrite heQ.
split; first exact hOr.
split; last exact: (@current_tangent_natural_cell_limit R h2 n m x T P hL q).
rewrite heQ (@current_tangent_approximate_tangent_scale R X NX hNX m
  (G T hT) x c hc) hCone.
exact: (@current_density_scaled_action R h2 n m
  (measure_restrict H (norm_tangent_cone NX B x))
  (measure_restrict_is_measure hH _) (fun _ => zeta b) P c hAct).
Qed.
End CurrentTangentWeightedSubmanifold.
