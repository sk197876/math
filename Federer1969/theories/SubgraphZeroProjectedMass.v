(** Federer (1969), 4.5.9 (11), pp. 483 and 488. In dimension zero the
    graph has one point, and the original projected variation is the
    unit Lebesgue measure on the one-point base. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric ZeroDimensionalCoefficients
  HilbertFormCompactness LipschitzUP LipschitzBasic CurrentSpaces
  CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed HausdorffMeasure HausdorffCountingMeasure
  MeasureBasic MeasureRestriction MeasurePushforward PointMassMeasure
  EuclideanLebesgueDimensions NormalTopSlabForm NormalTopSlab
  SubgraphCurrentBoundary SubgraphGraphMap SubgraphMassLocal
  SubgraphMassFormula.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphZeroProjectedMass.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation Z := (R_n R 0%N).
Local Notation IZ := (inner_metric_space (@euclidean_inner_productP R 0%N)).
Local Notation IX := (inner_metric_space (@euclidean_inner_productP R 1%N)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R 0%N)).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation ER := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation hU := (@normal_top_whole_interior R 0%N).
Local Notation rep :=
  (@is_integration_representable_current R h2 1%N 0%N setT hU).
Local Notation ambient T hT :=
  (@CurrentOpenAmbientVariation.value R h2 1%N 0%N setT hU T hT).
Local Notation Leb := (@euclidean_lebesgue_measure R 0%N).
Local Notation H := (@hausdorff_measure R IX 0%N).
Local Notation p := (@normal_top_projection R 0%N).

Variable f : Z -> R.
Local Notation S := (@subgraph_current_boundary R h2 0%N f).
Local Notation g := (@subgraph_graph_map R 0%N f).

(** Source for [subgraph_zero_base_lipschitz]: in dimension zero the
    hypothesis of Federer 4.5.9 (1), p. 482, follows from the singleton
    base and the distance inequality of 2.2.7, p. 64. Supporting lemma. *)
Lemma subgraph_zero_base_lipschitz :
  @is_locally_metric_lipschitz R EZ ER setT f.
Proof.
apply: metric_lipschitz_is_local.
exists 1; split; first exact: ltr01.
split; first exact: ler01.
move=> x y _ _.
by rewrite (zero_coordinate_vector x) (zero_coordinate_vector y)
  !mdistxx mulr0.
Qed.

(** Source for [subgraph_zero_projected_mass_exact]: the dimension-zero
    case of Federer 4.5.9 (11), p. 483. The graph formula of (1) and the
    unit H^0 mass of a singleton in 2.10.2(1), p. 171, give equality
    with L^0 on every base set. *)
Lemma subgraph_zero_projected_mass_exact (hS : rep S) :
  measure_pushforward p (ambient S hS) = Leb.
Proof.
have [hVar _] := @federer_4_5_9_1_mass R h2 0%N f
  subgraph_zero_base_lipschitz hS.
have hGraph : g @` setT = [set g 0].
  apply/seteqP; split=> [y [x _ <-]|y ->].
  - by rewrite (zero_coordinate_vector x).
  by exists 0.
apply: funext => B.
rewrite hVar /measure_pushforward /measure_restrict hGraph.
change (H ([set g 0] `&` (p @^-1` B)) = point_mass R 0 B).
case: (pselect (B 0)) => hB.
- have hSet : [set g 0] `&` (p @^-1` B) = [set g 0].
    apply/seteqP; split=> x; first by case.
    move=> hx; split=> //.
    change (B (p x)); by rewrite (zero_coordinate_vector (p x)).
  by rewrite hSet hausdorff_zero_singleton (@point_mass_in R Z 0 B hB).
- have hSet : [set g 0] `&` (p @^-1` B) = set0.
    apply/seteqP; split=> x //.
    move=> [_ hx]; apply: hB.
    change (B (p x)) in hx.
    by rewrite (zero_coordinate_vector (p x)) in hx.
  by rewrite hSet (measure_empty (@hausdorff_measure_is_measure R IX 0%N))
    (@point_mass_out R Z 0 B hB).
Qed.

(** Source for [subgraph_zero_projected_mass]: integration
    representability and the projected variation bound of Federer
    4.5.9 (11), p. 483, in degree zero. The right side is L^0,
    since the boundary term vanishes in this degree. *)
Theorem subgraph_zero_projected_mass :
  exists hS : rep S, forall B : set IZ,
    (ambient S hS (p @^-1` B) <= Leb B)%E.
Proof.
have hS := @subgraph_graph_variation_representable R h2 0%N f
  subgraph_zero_base_lipschitz.
exists hS => B.
change (is_true ((measure_pushforward p (ambient S hS) B) <= Leb B)%E).
by rewrite (subgraph_zero_projected_mass_exact hS).
Qed.

End SubgraphZeroProjectedMass.
