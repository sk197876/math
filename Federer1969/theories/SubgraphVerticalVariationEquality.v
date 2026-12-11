(** Federer (1969), 4.5.9 (10), pp. 482 and 488. The variation of
    the vertical contraction, projected onto the base, is exactly
    the variation of the base boundary. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentSpaces CurrentBoundary
  CurrentIntegrationCriterion CurrentOpenAmbientVariationSealed
  ExtendedRealOrderTopology
  MeasurePushforward NormalTopSlab NormalTopSlabForm NormalTopForms
  NormalTopCoefficient
  NormalTopStatement NormalTopBoundaryValue NormalTopPullbackField
  SubgraphCurrentStatement SubgraphCurrentBoundary SubgraphNormalTopInputs
  SubgraphSmoothingBoundaryContractions SubgraphProjectedActionVariation
  SubgraphBoundaryProjectedAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphVerticalVariationEquality.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation EZ := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation C := (@current_space R h2 n setT hV n).
Local Notation p := (@normal_top_projection R n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation V f := (@normal_top_last_current R h2 d (S f)).
Local Notation bd := (@current_boundary R h2 n d setT hV).
Local Notation repB := (@is_integration_representable_current R h2 n d setT hV).
Local Notation repX := (@is_integration_representable_current R h2
  (n + 1) d setT hU).
Local Notation varB T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n d setT hV T hT).
Local Notation varX Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) d setT hU Q hQ).

(** Source for [federer_4_5_9_10_vertical]: the vertical identity
    of Federer 4.5.9(10), p. 482. The upper bound is the smoothing
    inequality and the reverse bound follows from (7). *)
Theorem federer_4_5_9_10_vertical (f : Z -> R) (T : C) :
  @subgraph_current_hypotheses R h2 n T f ->
  exists (hB : repB (bd T)) (hVf : repX (V f)),
    measure_pushforward p (varX (V f) hVf) = varB (bd T) hB.
Proof.
move=> hHyp.
have [hB [hVf hUpper]] := @subgraph_smoothing_vertical_projected_bound
  R h2 d f T hHyp.
have [_ hRadon] := @subgraph_normal_top_inputs R h2 d f T hHyp.
have [_ hProjected _] := hRadon.
rewrite normal_top_last_variation_current in hProjected.
have hLower := @subgraph_projected_boundary_action_variation R h2 d
  (V f) hVf (bd T) hB hProjected.
exists hB, hVf; apply: funext => B; apply/eqP.
rewrite eq_le; apply/andP; split; first exact: hUpper B.
apply: hLower => phi.
have hI := @federer_4_5_9_7 R h2 d f T hHyp phi.
by rewrite (normal_top_form_value_eq hI) normrN.
Qed.

End SubgraphVerticalVariationEquality.
