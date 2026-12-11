(** Federer (1969), 4.5.9(5), pp. 491–493. Positive upper
    Hausdorff content density of the endpoint set implies positive
    upper density of the actual boundary variation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric NormalTopCoefficient NormalTopSlabForm
  CurrentSpaces CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws EuclideanLebesgueDimensions
  MetricDensities MetricDensityNumericalBounds MeasureRestriction
  TopologicalBorel HausdorffMeasure HausdorffSubcriticalMetricDensity
  GaussGreenExteriorNormal SubgraphCurrentHead SubgraphCurrentStatement
  SubgraphCurrentBoundary SubgraphCoreEndpointProjectionSet
  SubgraphCoreEndpointContentLine SubgraphCoreEndpointContentComparison
  SubgraphCoreEndpointSelectedPerimeter.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreEndpointActualContent.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation X d := (inner_metric_space
  (@euclidean_inner_productP R (d.+1+1))).
Local Notation Z d := (inner_metric_space (@euclidean_inner_productP R d.+1)).
Local Notation hU d := (@normal_top_whole_interior R d.+1).
Local Notation hV d := (@normal_top_base_interior R d.+1).
Local Notation S d f := (@subgraph_current_boundary R h2 d.+1 f).
Local Notation C d := (@current_space R h2 d.+1 setT (hV d) d.+1).
Local Notation rep d := (@is_integration_representable_current R h2
  (d.+1+1) d.+1 setT (hU d)).
Local Notation gamma d f hS := (@CurrentOpenAmbientVariation.value
  R h2 (d.+1+1) d.+1 setT (hU d) (S d f) hS).
Local Notation phi d := (@hausdorff_scale_measure R (X d) d.+1 +oo).
Local Notation D d f := (@subgraph_core_endpoint_set R d.+1 f).
Local Notation E f := (subgraph_current_jump f).
Local Notation lo f := (subgraph_current_lower f).
Local Notation hi f := (subgraph_current_upper f).
Local Notation Q d f s := ([set x : Z d | s <= f x]).

(** Source for [endpoint_upper_positive_of_zero]:
    The zero-value comparison implies positivity of the other
    quantity wherever the given one is positive. This is used
    for the upper densities in Federer 4.5.9(5), p. 493. *)
Local Lemma endpoint_upper_positive_of_zero (q v : \bar R) :
  (0 <= v)%E -> (v = 0%E -> q = 0%E) -> (0 < q)%E -> (0 < v)%E.
Proof.
move=> hV hImp hQ; rewrite ltNge; apply/negP=> hV'.
have e : v = 0%E by apply/eqP; rewrite eq_le hV' hV.
by move: hQ; rewrite (hImp e) ltxx.
Qed.

(** Source for [subgraph_core_endpoint_actual_content_density_comparison]:
    the inclusion L subset M in Federer 4.5.9(5), p. 493, with the
    selected open radius and projected boundary supplied by 4.2.1
    and (6),(9) as in the original proof. *)
Theorem subgraph_core_endpoint_actual_content_density_comparison (d : nat) :
  forall (T : C d) (f : Z d -> R),
  @subgraph_current_hypotheses R h2 d.+1 T f ->
  forall hS : rep d (S d f), gamma d f hS (~` subgraph_current_core f) = 0%E ->
  forall Nbad : set (Z d), borel_set Nbad -> Nbad `<=` E f ->
  @hausdorff_measure R (Z d) d Nbad = 0%E ->
  (forall b, (E f `\` Nbad) b -> exists u : Z d,
    forall s : R, (lo f b < s%:E < hi f b)%E ->
      @is_gauss_green_exterior_normal R d.+1 (Q d f s) b u) ->
  forall a : X d,
  (0 < @upper_metric_density R (X d) d.+1
    (measure_restrict (phi d) (D d f)) a)%E ->
  (0 < @upper_metric_density R (X d) d.+1 (gamma d f hS) a)%E.
Proof.
case: d=> [|j] T f hHyp hS hCarried Nbad hNBorel hNE hHN hNormals a hPos.
- have [hF _ _] := hHyp.
  pose mu := gamma 0 f hS.
  have hm := @current_open_ambient_variation_measure R h2 2 1
    setT (hU 0) (S 0 f) hS.
  have hnn := (@metric_densities_nonnegative R (X 0) 1 mu a hm).2.
  apply: (endpoint_upper_positive_of_zero hnn _ hPos)=> hZero.
  apply: (@subgraph_core_endpoint_content_zero_density_line R h2 f Nbad
    hF hNE hHN hNormals a mu hm _ hZero) => r hr.
  exact: (@subgraph_core_endpoint_select_projected_perimeter R h2 0 T f
    hHyp hS hCarried Nbad hNBorel hNE a r hr).
have [hF _ _] := hHyp.
pose mu := gamma j.+1 f hS.
have hm := @current_open_ambient_variation_measure R h2 (j.+2+1) j.+2
  setT (hU j.+1) (S j.+1 f) hS.
have hnn := (@metric_densities_nonnegative R (X j.+1) j.+2 mu a hm).2.
apply: (endpoint_upper_positive_of_zero hnn _ hPos)=> hZero.
apply: (@subgraph_core_endpoint_content_zero_density R h2 j f Nbad
  hF hNE hHN hNormals a mu hm _ hZero) => r hr.
have [s [hs [hP [_ hM]]]] :=
  @subgraph_core_endpoint_select_projected_perimeter R h2 j.+1 T f
    hHyp hS hCarried Nbad hNBorel hNE a r hr.
by exists s; split=> //; exists hP.
Qed.
End SubgraphCoreEndpointActualContent.
