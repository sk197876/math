(** Federer (1969), 4.5.9 (1), pp. 482 and 486. On each open ball the
    boundary of the subgraph agrees with the graph current of the modified
    function over the cube. Its variation there is Hausdorff measure on
    the original graph. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentSpaces CurrentDomain
  CurrentSupportGeometry SmoothCompactSet EuclideanCompactSourceSeparation
  CurrentLocalRepresentation CurrentIntegrationCriterion CurrentEvaluation
  CurrentOpenRestriction CurrentOpenRestrictionLocality
  CurrentLocalOpenTraceRepresentation CurrentVariationCongruence
  NormalisedCurrentSealed CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws OpenSubtypeTraceMeasure MeasureRestriction
  MeasurePushforward LipschitzUP HausdorffMeasure
  CurrentFlatLipschitzPushforwardSealed OpenEuclideanCharacteristicCurrent
  NormalTopSlab NormalTopSlabForm SubgraphCurrentBoundary SubgraphGraphMap
  SubgraphLipschitzModification SubgraphBoxProduct SubgraphBoxAction
  SubgraphBoxTop SubgraphPushforwardAction SubgraphPushforwardImage
  SubgraphMassChartMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphMassLocal.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation EX := (real_norm_metric_space hNX).
Local Notation IX :=
  (inner_metric_space (@euclidean_inner_productP R (n + 1))).
Local Notation hFullZ :=
  (fun (x : Z) (_ : True) => norm_full_domain_interior NZ x).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C := (@current_space R h2 (n + 1) setT hU n).
Local Notation rep :=
  (@is_integration_representable_current R h2 (n + 1) n setT hU).
Local Notation mu T hT :=
  (@NormalisedCurrent.measure R h2 (n + 1) n setT hU T hT).
Local Notation amb T hT :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) n setT hU T hT).
Local Notation Qo r := (@subgraph_open_cube R n r).
Local Notation A r hr := (@open_euclidean_characteristic_current R h2 n setT
  hFullZ (Qo r) (@subgraph_open_cube_measurable R n r hr)).
Local Notation H := (@hausdorff_measure R IX n).
Local Notation W r := ([set y : EX | NX y < r]).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation g := (subgraph_graph_map f).
Local Notation ft r := (subgraph_lipschitz_modification f r).
Local Notation gt r := (subgraph_graph_map (ft r)).
Local Notation Push r hr := (@CurrentFlatLipschitzPushforward.value R h2 n
  (n + 1) n setT setT hFullZ hU (gt r) (fun _ _ => Logic.I)
  (subgraph_modification_graph_local hLip hr) (A r hr)
  (@subgraph_open_cube_flat R h2 n r hr)).

(** Source for [subgraph_graph_variation_representable]: the variation
    formula of Federer 4.5.9 (1), proof on p. 486, applies to the actual
    current S. On each compact test support S agrees with a current
    represented by integration. This is the locality of 4.1.7, p. 358
    (supplied proof detail). *)
Lemma subgraph_graph_variation_representable : rep S.
Proof.
apply: current_compact_agreement_representation => K.
have [c [hc hK]] := norm_compact_source_radius (smooth_compact_is_compact K).
have hr : 0 < c + 1 by rewrite addr_gt0.
have [hP _] := subgraph_mass_chart_measure h2 hLip hr.
exists (Push (c + 1) hr); split; first exact: hP.
move=> psi hpsi.
apply: (federer_4_5_9_1_action hLip hr
  (subgraph_modification_graph_local hLip hr)) => y hy.
by apply: (le_lt_trans (hK y (hpsi y hy))); rewrite ltrDl.
Qed.

(** Source for [subgraph_graph_ball_image]: the graph used to compute
    the local variation in Federer 4.5.9, proof of (1), p. 486, agrees
    with the original graph inside the ball. The base point of either
    graph has norm at most that of its image (supplied proof detail). *)
Lemma subgraph_graph_ball_image r :
  gt r @` Qo r `&` W r = g @` setT `&` W r.
Proof.
apply/seteqP; split=> _ [[x hx <-] hy]; split.
- have hxr := le_lt_trans (subgraph_graph_norm_ge (ft r) x) hy.
  rewrite (subgraph_graph_modification_agree f hxr); by exists x.
- exact: hy.
- have hxr := le_lt_trans (subgraph_graph_norm_ge f x) hy.
  exists x; first exact: subgraph_ball_cube hxr.
  by rewrite (subgraph_graph_modification_agree f hxr).
- exact: hy.
Qed.

(** Source for [subgraph_graph_local_variation]: within the ball the
    variation of S is H^n restricted to im g, Federer 4.5.9 (1), proof
    on p. 486. The equal open restrictions have equal variation traces
    by the postscript of 4.1.31, p. 390 (supplied proof detail). *)
Lemma subgraph_graph_local_variation (hS : rep S) (r : R) (hr : 0 < r)
    (B : set EX) :
  amb S hS (W r `&` B) = H (g @` setT `&` (W r `&` B)).
Proof.
have [hP eP] := subgraph_mass_chart_measure h2 hLip hr.
have hW y : W r y -> norm_domain_interior NX (W r) y.
  have -> : W r = (fun x => NX (x - 0) < r).
    by apply: funext => x; rewrite subr0.
  exact: (@norm_open_ball_domain_interior R X NX hNX 0 r y).
have hWU : W r `<=` setT by [].
pose restrict := @current_open_restriction R h2 (n + 1) n
  (W r) setT hW hU hWU.
have eR : restrict S = restrict (Push r hr).
  apply: current_values_extensional => psi.
  rewrite /restrict !current_open_restriction_evaluation.
  apply: (federer_4_5_9_1_action hLip hr
    (subgraph_modification_graph_local hLip hr)).
  by rewrite current_open_test_extension_support => y [hy _].
have hRS := current_local_open_restriction_representable hW hWU hS.
have hRP := current_local_open_restriction_representable hW hWU hP.
have e := current_variation_current_congruence hRS hRP eR.
rewrite !current_local_open_restriction_variation in e.
have eTrace : measure_restrict (mu S hS) [set y : UT | W r (set_val y)] =
    measure_restrict (mu (Push r hr) hP) [set y : UT | W r (set_val y)].
  rewrite -!(@open_subtype_trace_pushforward R EX (W r) setT hWU) e.
  by [].
rewrite current_open_ambient_variation_actual /measure_pushforward.
change (measure_restrict (mu S hS) [set y : UT | W r (set_val y)]
  (set_val @^-1` B) = H (g @` setT `&` (W r `&` B))).
rewrite eTrace /measure_restrict eP.
have eB : (@set_val EX setT) @`
    ([set y : UT | W r (set_val y)] `&` set_val @^-1` B) = W r `&` B.
  apply/seteqP; split=> [_ [y [hyW hyB] <-] //|y hy].
  by exists (exist _ y (mem_set Logic.I)).
by rewrite eB !setIA subgraph_graph_ball_image.
Qed.

End SubgraphMassLocal.
