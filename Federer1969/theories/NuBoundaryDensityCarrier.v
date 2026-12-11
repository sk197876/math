(** Federer (1969), 4.2.15, p. 412, lines 25--30, modulo nu on
    p. 431. Apply the integral-geometric null criterion to the
    small-density result and refine to disjoint compact charts. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentBoundary CurrentSlicesUP
  IntegralCurrentClassesUP MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasurePushforward MeasureRestriction MetricDensities
  LebesgueScalarMeasure EuclideanLebesgueDimensions EuclideanBallVolume
  OrthogonalProjectionProbability EuclideanProjectionSpace
  ProjectedVolumeMeasurability IntegralGeometricMeasure
  IntegralGeometricNullSets
  GeometricHausdorffNullComparison TopologicalBorel HausdorffMeasure
  FlatChainsModNuCongruence FlatChainsModNuMass FlatChainsModNuSplit
  DeformationTheoremStatement NuDeformationStatement NuDeformationClasses
  NuDeformationTranslationVariation BoundaryRectifiabilityBallSlice
  BoundaryRectifiabilityLocalReplacement RectifiableCompactChartsUP
  NuBoundaryDensityNull NuBoundaryDensityChartCover
  NuBoundaryDensityDisjointCharts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryDensityCarrier.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm ip).
Local Notation ET := (inner_metric_space ip).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation gif p := (@is_integral_flat_current R h2 n Full hFull p).
Local Notation Cong p := (@nu_congruent R h2 n Full hFull nu p).
Local Notation Mnu p := (@nu_mass R h2 n Full hFull nu p).
Local Notation part p := (@nu_split_part R h2 n Full hFull nu p).
Local Notation rectMod p := (@nu_deformation_in_class R h2 n nu p
  (@nu_rect_classes R h2 n Full hFull nu p)).
Local Notation gamma p := (@deformation_theorem_constant R n p).
Local Notation Ball x r := (@current_slice_closed_sublevel R n Full
  (ball_distance x) r).
Local Notation L1 := (@lebesgue_scalar_measure R).
Variable j : nat.
Hypothesis hmn : (j.+1 <= n)%N.
Variable T : C j.+1.
Local Notation Src := (R_n R j.+1).
Local Notation mu := (@nu_deformation_variation R h2 n nu j.+1 T).
Local Notation IG := (@integral_geometric_measure R n j.+1 hmn 1%E).
Local Notation c := (replacement_constant (gamma j) j.+1).
Local Notation eta := (c ^+ j.+1 / (2 * euclidean_unit_ball_volume R j.+1)).

(** Source for [nu_boundary_density_chart_carrier_of_null_variation]:
    the carrier step of Federer 4.2.15, p. 412, using the modular
    null-variation criterion of (4.2.14)^nu, p. 431. *)
Theorem nu_boundary_density_chart_carrier_of_null_variation :
  (0 < nu)%N -> gif j.+1 T -> (Mnu j.+1 T < +oo)%E ->
  Cong j (bd j T) 0 ->
  (forall x : X, measure_almost_everywhere L1 [set r | 0 < r ->
    rectMod j (bd j (part j.+1 (Ball x r) T))]) ->
  (forall E, IG E = 0%E -> mu E = 0%E) ->
  exists (K : nat -> set Src) (psi : nat -> Src -> X),
    (forall i, @is_uniform_compact_rectifiable_chart R j.+1 n 2
      (K i) (psi i)) /\
    (forall i q, i <> q -> (psi i @` K i) `&` (psi q @` K q) = set0) /\
    mu (~` \bigcup_i (psi i @` K i)) = 0%E.
Proof.
move=> hNu hT hMT hCycle hRect hIG.
have [hm [hr ht]] := nu_deformation_variation_laws hT hMT.
have hFin : (mu setT < +oo)%E by rewrite ht.
have hTop := @nu_boundary_density_null R h2 n nu j T hT hMT hCycle hNu hRect.
have hGamma : 0 <= gamma j by rewrite /deformation_theorem_constant
  mulr_ge0 ?exprn_ge0 ?ler0n.
have hc : 0 < c by rewrite /replacement_constant invr_gt0 !mulr_gt0
  ?ltr_wpDl ?ltr0n.
have [_ hAlpha] := euclidean_unit_ball_volumeE R j.+1.
have heta : (0 < eta%:E)%E.
  by rewrite lte_fin divr_gt0 ?mulr_gt0 ?exprn_gt0 ?ltr0n.
have eR : measure_restrict mu setT = mu.
  by apply: funext=> E; rewrite /measure_restrict setTI.
have hDens : measure_almost_everywhere_on mu setT [set x |
    (0 < upper_metric_density j.+1 (measure_restrict mu setT) x)%E].
  rewrite eR /measure_almost_everywhere_on.
  apply: (measure_null_subset hm _ hTop) => x [_ hX].
  have hU : (upper_metric_density j.+1 mu x <= 0)%E.
    by rewrite leNgt; apply/negP=> h; exact: hX h.
  exact: le_lt_trans
    (le_trans (@metric_densities_ordered R ET j.+1 mu x) hU) heta.
have hProjNull (K : set ET) : compact K ->
    measure_almost_everywhere (@orthogonal_projection_probability R n j.+1 hmn)
      [set p | euclidean_lebesgue_measure j.+1
        (euclidean_projection_linear p @` K) = 0%E] -> mu K = 0%E.
  move=> hK hP; apply: hIG.
  apply/(@integral_geometric_projection_null_iff R n j.+1 hmn 1%E K
    (lexx _)).
  exists K; split=> //; split; last exact hP.
  exact: closed_borel_set (compact_closed (@metric_hausdorff R ET) hK).
have hCar := @nu_boundary_density_rectifiable_carrier R n j hmn mu hm hr
  hFin hDens hProjNull.
have hHnull E : (@hausdorff_measure R ET j.+1 E = 0)%E -> mu E = 0%E.
  move=> hE; apply: hIG.
  exact: (@integral_geometric_hausdorff_null R n j.+1 hmn 1%E E (lexx _) hE).
have [D [K [psi [hD [hK hNull]]]]] :=
  @nu_boundary_density_compact_chart_cover R n j mu hm hCar hHnull.
exact: (@nu_boundary_density_disjoint_charts R n j.+1 mu hm hr hFin
  _ D K psi hD hK hNull).
Qed.
End NuBoundaryDensityCarrier.
