(** Menne (2010), proof of Lemma 3.15(3) and (6), pp. 394, 396,
    and Menne (2012), proof of Lemma 5.7(8), p. 33.
    Federer 2.8.5 selects disjoint closed balls from the family.
    The selected radii with factor five cover the original union. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal topology lra.
From Federer Require Import EuclideanInnerProduct InnerMetric EuclideanMetricSeparability
  MetricClosedBalls CoveringFamilyUP CoveringFamilyLaws CountablyClosedFamilyUP
  DiametricRegularityUP DiameterWeightLaws WeightedCoverSelectionUP WeightedCoverSelection
  WeightedEnlargements BallEnlargementBound SeparableClosedCover DisjointDenseBallFamilies.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallSelection.
Variables (R : realType) (n : nat).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation B := (@metric_closed_ball R Y).
Variables (family : set (set Y)) (a : set Y -> Y) (t : set Y -> R) (r : R).

Theorem menne_3_15_disjoint_fivefold_balls :
  (forall S, family S -> 0 < t S) ->
  (forall S, family S -> t S <= r) ->
  (forall S, family S -> S = B (a S) (t S)) ->
  exists D : set (set Y), D `<=` family /\ countable D /\
    (forall S T, D S -> D T -> S <> T -> S `&` T = set0) /\
    (\bigcup_(S in family) S) `<=` \bigcup_(S in D) B (a S) (5*t S).
Proof.
move=> positive radius_bound represents.
have bounded S : family S -> metric_set_bounded S.
  by move=> hS; rewrite (represents S hS); apply: covering_closed_ball_bounded; exact: ltW (positive S hS).
have [w w_law] := real_diameter_weight_exists bounded.
have nonempty S : family S -> S <> set0.
  move=> hS empty.
  have centre_in : S (a S).
    by rewrite {1}(represents S hS) /metric_closed_ball /= mdistxx; exact: ltW (positive S hS).
  by move: centre_in; rewrite empty.
have w0 S : family S -> 0 <= w S := fun hS => diameter_weight_nonnegative w_law hS.
have wbound : exists M, forall S, family S -> w S <= M.
  exists (r+r)=> S hS.
  have rbound := radius_bound S hS.
  have hS' : family (B (a S) (t S)) by rewrite -(represents S hS).
  rewrite (represents S hS).
  apply: le_trans (diameter_weight_ball_bound w_law hS' (ltW (positive S hS))) _.
  exact (lerD rbound rbound).
have two : 1 < (2 : R) by rewrite ltr1n.
pose D := weighted_cover_selection nonempty w0 wbound two.
have selection := weighted_cover_selection_specification nonempty w0 wbound two.
have D_family := weighted_selection_members selection.
have [dense_set [dense_count dense_law]] := @euclidean_metric_separable R n.
have D_count : countable D.
  apply: (disjoint_family_meeting_countable_set (weighted_selection_disjoint selection) dense_count).
  move=> S hD; have hS := D_family S hD; rewrite (represents S hS).
  have [x [x_dense near]] := @metric_dense_point_near R Y dense_set dense_law (a S) (t S) (positive S hS).
  by exists x; split=> //; exact: ltW near.
have covers_good : (\bigcup_(S in family) S) `<=` \bigcup_(S in D) B (a S) (5*t S).
  move=> z hz.
  have [S hD hhat] := weighted_selection_enlargement_cover selection hz.
  have hS := D_family S hD.
  exists S=> //.
  have hp := ltW (positive S hS).
  have family_ball : family (B (a S) (t S)) by rewrite -(represents S hS).
  have inc := diameter_enlargement_ball_bound w_law (ler0n R 2) family_ball hp.
  have factor : (1+2*2 : R) = 5 by lra.
  rewrite factor in inc.
  apply: inc; by rewrite -(represents S hS).
exists D; split=> //; split=> //; split=> //.
exact: weighted_selection_disjoint selection.
Qed.

End BallSelection.
