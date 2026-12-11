(** Federer (1969), 4.5.9 (13), pp. 483 and 489. The variation
    of the boundary of the original top current is the integral
    of the superlevel boundary variations on every Borel set. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed NormalTopSlabForm NormalTopCoefficient
  EuclideanLebesgueDimensions LebesgueScalarMeasure MeasureUP
  MeasureAlmostBasic MeasureIntegralUP PartialFunctionBasic
  TopologicalBorel
  SubgraphCurrentStatement SubgraphHeightLevelPushforward
  SubgraphHeightBoundarySlice SubgraphHeightSliceEndpoint
  SubgraphLevelVariationBorel
  SubgraphHeightIntegralCoordinate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphHeightCoarea.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation YT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R 1))).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C m := (@current_space R h2 n setT hV m).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation rep := (@is_integration_representable_current R h2 n d setT hV).
Local Notation var Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV Q hQ).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hyp f T := (@subgraph_current_hypotheses R h2 n T f).
Local Notation level f H s := (@subgraph_height_level_current R h2 n f
  (let: And3 hf _ _ := H in hf) s).

(** Source for [federer_4_5_9_13_variation]: the second identity in
    Federer 4.5.9 (13), p. 483, proved on p. 489. Each integral uses
    the actual variation of the boundary of the superlevel current
    for almost every height. *)
Theorem federer_4_5_9_13_variation (f : Z -> R) (T : C n) (hHyp : hyp f T)
    (hB : rep (bd T)) (A : set EZ) : borel_set A ->
  is_measure_integral Leb (partial_function_total
    (fun s : R => @subgraph_level_variation R h2 d (bd (level f hHyp s)) A))
    (var (bd T) hB A).
Proof.
move=> hA.
apply: subgraph_height_integral_coordinate.
pose Q (y : YT) := bd (level f hHyp (y ord0)).
apply: (@subgraph_projected_slice_variation R h2 d f T hHyp Q hB A hA).
apply: (measure_almost_everywhere_and (euclidean_lebesgue_is_measure R 1)).
- exact: (@subgraph_height_level_boundary_representable R h2 d f T hHyp).
exact: (@subgraph_boundary_height_slice_level_almost R h2 d f T hHyp).
Qed.

End SubgraphHeightCoarea.
