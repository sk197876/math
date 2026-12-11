(** Federer (1969), 4.5.9(5), pp. 491–493. The endpoint
    comparison and the characteristic boundary carrier together
    identify the original core measure on every subset. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormMetric HilbertFormCompactness NormalTopSlab
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP MeasureNullModification
  MeasurableFunctionUP SummableRealFunctionUP MetricDensities MetricClosedBalls
  HausdorffMeasure HausdorffSubcriticalMetricDensity GaussGreenExteriorNormal
  SubgraphCurrentHead SubgraphCoreEndpointProjectionSet
  SubgraphCoreExceptionalCylinder
  SubgraphCoreEndpointContentCarrier SubgraphCoreEndpointCarrierRemainder
  SubgraphCoreReducedBoundary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreCarrierFromEndpoints.
Variable R : realType.
Variable j : nat.
Local Notation n := (j.+1).
Local Notation N := (n+1)%N.
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hInner := (@euclidean_inner_productP R N).
Local Notation X := (inner_metric_space hInner).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hInner)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hH := (@hausdorff_measure_is_measure R X n).
Local Notation H := (@hausdorff_measure R X n).
Local Notation p := (@normal_top_projection R n).
Local Notation h := (@normal_top_height R n).
Variable f : R_n R n -> R.
Hypothesis hF : is_measure_measurable_function Leb (real_total_integrand f).
Local Notation A := (subgraph_current_region f).
Local Notation C := (subgraph_current_core f).
Local Notation B := (@subgraph_core_reduced_boundary R n f).
Local Notation D := (@subgraph_core_endpoint_set R n f).
Local Notation E := (subgraph_current_jump f).
Local Notation lo := (subgraph_current_lower f).
Local Notation hi := (subgraph_current_upper f).
Local Notation phi := (@hausdorff_scale_measure R X n +oo%E).
Variable (mu : set X -> \bar R) (Bad : set Z).
Local Notation L := [set x : X |
  (0 < @upper_metric_density R X n (measure_restrict phi D) x)%E].
Local Notation M := [set x : X | (0 < @upper_metric_density R X n mu x)%E].

(** Source for [subgraph_core_carrier_from_endpoints]: the
    last comparison on p. 493, using the original normal of (17)
    and the exact boundary measure of 4.5.6. *)
Theorem subgraph_core_carrier_from_endpoints :
  @hausdorff_measure R Z j Bad = 0%E ->
  (forall b, (E `\` Bad) b -> forall x : X, p x = b ->
    (lo b < (h x)%:E < hi b)%E -> B x) ->
  mu = measure_restrict H B ->
  measure_almost_everywhere_on H (~` B) [set x : X |
    partial_function_graph (@metric_density R XT n mu) x 0%E] ->
  L `<=` M -> mu = measure_restrict H C.
Proof.
move=> hBad hNormal eMu hZero hLM.
have hC : B `<=` C := @subgraph_core_reduced_boundary_subset R n f hF.
pose J := p @^-1` Bad.
have hJ : H J = 0%E := @subgraph_core_exceptional_cylinder_null R j Bad hBad.
have hSubset : (C `\` (D `|` B)) `<=` J.
  move=> x [[hLo hHi] hx].
  apply: contrapT=> hNot.
  have hL : (lo (p x) < (h x)%:E)%E.
    rewrite lt_neqAle hLo andbT; apply/eqP=> he.
    apply: hx; left; left; exact: esym he.
  have hU : ((h x)%:E < hi (p x))%E.
    rewrite lt_neqAle hHi andbT; apply/eqP=> he.
    by apply: hx; left; right.
  have hE : E (p x) := lt_trans hL hU.
  apply: hx; right.
  apply: (hNormal (p x) (conj hE hNot) x erefl).
  by rewrite hL hU.
have hD := @subgraph_core_endpoint_content_carrier R N n D.
have hM : H (M `\` B) = 0%E.
  apply: (measure_null_subset hH _ hZero)=> x [hx hNot].
  split; first exact hNot.
  move=> hZ.
  have eU : @upper_metric_density R X n mu x = @upper_metric_density R XT n mu
    x.
    by [].
  by move: hx; rewrite /M /= eU hZ.1 ltxx.
have [_ eBC] := @subgraph_core_endpoint_carrier_remainder R X H B C D L M J
  hH hC hSubset hJ hD hLM hM.
by rewrite eMu eBC.
Qed.
End SubgraphCoreCarrierFromEndpoints.
