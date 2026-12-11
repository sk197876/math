(** Federer (1969), 4.3.17(1), p. 457. The density, Gauss
    tangent plane, and original orientation of a finite oriented
    manifold patch supply the numerical data for the chart limit. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import
  GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness InnerOwnNormTopology TangentConeUP MetricDensities
  MetricClosedBalls RectifiableSetUP RectifiableDensityTangent HausdorffMeasure
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP CurrentSpaces CurrentDomain CurrentIntegrationCriterion
  CurrentCoefficientNorms EuclideanFullDomainMeasure CurrentOrientationSealed
  CurrentOpenAmbientVariationSealed EuclideanSubmanifoldUP
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationNormalized SubmanifoldPositiveOriginalOrientation
  SubmanifoldApproximateTangent MeasureApproximateTangentUP
  RectifiableTangentPlaneUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentSubmanifoldData.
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
Local Notation H := (@hausdorff_measure R IT m).
Local Notation HN := (@hausdorff_measure R XT m).
Local Notation V := (real_norm_metric_space (@current_vector_mass_real_norm R
  h2 n m)).
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variable zeta : BT -> V.
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m Full hFull T.
Local Notation Gamma := (@CurrentOpenAmbientVariation.value
  R h2 n m Full hFull T hT).
Local Notation Orient := (@CurrentOrientation.value R h2 n m Full hFull T hT).
Variable hB : @is_euclidean_submanifold R n m 1 B.
Variable hZ : @is_submanifold_orienting_field R h2 n m B zeta.
Variable hA : @is_submanifold_orientation_current R h2 n m Full hFull B zeta T.

(** Source for [current_tangent_submanifold_data]:
    The original finite submanifold carrier has density one and its usual
    tangent almost everywhere by 3.2.19. The current variation and orienting
    field are the ones in 4.1.7. This supports Federer 4.3.17(1), pp.
    457–458. *)
Theorem current_tangent_submanifold_data :
  is_measure_m_rectifiable H m B -> measure_measurable H B ->
  Gamma = measure_restrict H B /\
  measure_almost_everywhere_on H B [set x : IT |
    partial_function_graph (@metric_density R XT m Gamma) x 1%E /\
    measure_approximate_tangent_cone hNX Gamma m x = norm_tangent_cone NX B x /\
    exists b : BT, set_val b = x /\
      partial_function_graph Orient (@euclidean_full_domain_point R n x) (zeta
      b)].
Proof.
move=> hRect hMeas.
have hHN := @hausdorff_measure_is_measure R XT m.
have hH := @hausdorff_measure_is_measure R IT m.
have hBFin : (HN B < +oo)%E by rewrite inner_own_norm_hausdorff; exact hRect.2.
have hFinite (K : set XT) (_ : @compact XT K) (_ : K `<=` Full) :
    (HN (B `&` K) < +oo)%E.
  apply: (le_lt_trans _ hBFin).
  apply: (measure_mono hHN)=> x hx; exact hx.1.
have [hGamma _] := @submanifold_orientation_current_normalized R h2 n m
  Full hFull B zeta T hA (subsetT _) hB hFinite hZ hT.
have eH : HN = H.
  apply: funext=> A; exact: inner_own_norm_hausdorff.
rewrite eH in hGamma; split; first exact hGamma.
have hOne := (@federer_3_2_19 R m n B hRect hMeas).1.
have hPlane := @submanifold_approximate_tangent_almost R n m 1 B
  (leqnn 1) hB hRect hMeas.
have hBad := @measure_null_union R IT H hH _ _ hOne hPlane.
apply: (measure_null_subset hH _ hBad)=> x [hx hNot].
apply: contrapT => hOutside; apply: hNot.
have [hD _] : (fun x : IT =>
    partial_function_graph (metric_density m (measure_restrict H B)) x 1%E /\
    is_m_dimensional_approximate_tangent m (measure_restrict H B) x) x.
  apply: contrapT => hBadOne; apply: hOutside; left; exact: (conj hx hBadOne).
have hPlaneAt : measure_approximate_tangent_cone hNX (measure_restrict H B)
    m x = norm_tangent_cone NX B x.
  apply: contrapT => hBadPlane; apply: hOutside; right; exact: (conj hx
  hBadPlane).
rewrite hGamma; split.
- change (partial_function_graph (@metric_density R XT m (measure_restrict H B))
    x 1%E).
  have he r : @metric_ball_density R XT m (measure_restrict H B) x r =
      @metric_ball_density R IT m (measure_restrict H B) x r.
    have eB : @metric_closed_ball R XT x r = @metric_closed_ball R IT x r.
      apply/seteqP; split=> y; by rewrite /metric_closed_ball /=
        real_norm_metric_distanceE inner_metric_distanceE.
    by rewrite /metric_ball_density eB.
  have e : @metric_ball_density R XT m (measure_restrict H B) x =
      @metric_ball_density R IT m (measure_restrict H B) x := funext he.
  apply: (@metric_density_graph R XT m (measure_restrict H B) x 1%E).2.
  rewrite /upper_metric_density /lower_metric_density e.
  exact: (@metric_density_graph R IT m (measure_restrict H B) x 1%E).1 hD.
split; first exact hPlaneAt.
pose b : BT := exist _ x (mem_set hx).
exists b; split; first reflexivity.
apply: (@submanifold_positive_original_orientation_at_point R h2 n m Full
  hFull B (subsetT _) hB hBFin zeta hZ T hA 1 ltr01 T hT _ b
  (@euclidean_full_domain_point R n x)); [by rewrite scale1r|reflexivity].
Qed.
End CurrentTangentSubmanifoldData.
