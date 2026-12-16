(** OpenAI (2026), Lemma 6.4. Two bounds in the selection of balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP
  CoveringFamilyLaws EuclideanMetricSeparability MeasureUP MeasureBasic
  MetricDiameterUP MetricDiameter SphericalEuclideanSections CountablyClosedFamilyUP
  WeightedCoverSelectionUP WeightedCoverSelection DisjointDenseBallFamilies
  CardinalInjection SeparableClosedCover.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChargeSelection.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation U := (@metric_open_ball R X).
Local Notation measure := (set X -> \bar R).
Variables (Z : set X) (r : X -> R).
Hypotheses (mp : (0 < m)%N) (rp : forall x, Z x -> 0 < r x).
Local Notation w A := (fine (@extended_metric_diameter R X A)).

(** Source for [aer_charge_diameter]: blueprint eq:pk:cb:diam.
    On a closed ball of positive radius the diameter has a
    finite real value. *)
Lemma aer_charge_diameter x : Z x -> w (B x (r x)) = r x+r x.
Proof.
move=> hx; by rewrite (positive_dimensional_euclidean_closed_ball_diameter
  x mp (ltW (@rp _ hx))).
Qed.

(** Source for [aer_charge_selection]: blueprint eq:pk:cb:first.
    Select a countable disjoint family. Every original ball
    meets a selected ball of at least half its radius. *)
Theorem aer_charge_selection (L : R) :
    (forall x, Z x -> r x <= L) ->
    exists D : set X, [ /\ D `<=` Z, countable D,
      (forall x y, D x -> D y -> x <> y ->
        B x (r x) `&` B y (r y) = set0) &
      forall x, Z x -> exists y, [ /\ D y, r x <= 2* r y &
        mdist y x <= 3* r y ] ].
Proof.
move=> bound.
pose F := [set A : set X | exists x, Z x /\ A = B x (r x)].
pose d := fun A => w A.
have nonempty A : F A -> A <> set0.
  move=> [x [zx ->]] empty.
  have self : B x (r x) x by rewrite /metric_closed_ball /= mdistxx; exact (ltW (@rp _ zx)).
  by rewrite empty in self.
have nonneg A : F A -> 0 <= d A.
  move=> [x [zx ->]]; rewrite /d (aer_charge_diameter zx).
  exact (addr_ge0 (ltW (@rp _ zx)) (ltW (@rp _ zx))).
have bounded : exists M, forall A, F A -> d A <= M.
  exists (L+L)=> A [x [zx ->]].
  by rewrite /d (aer_charge_diameter zx); exact (lerD (@bound _ zx) (@bound _ zx)).
have two : (1:R) < 2 by rewrite ltr1n.
pose G := weighted_cover_selection nonempty nonneg bounded two.
have chosen : is_weighted_cover_selection F d 2 G :=
  weighted_cover_selection_specification nonempty nonneg bounded two.
have sub := weighted_selection_members chosen.
have dis := weighted_selection_disjoint chosen.
have represent A : exists x, F A -> Z x /\ A = B x (r x).
  case: (pselect (F A))=> [[x hx]|absent].
  - by exists x.
  by exists 0=> /absent.
have [centre repr] := choice represent.
have [T [tc dense]] := euclidean_metric_separable R m.
have gc : countable G.
  apply: (disjoint_family_meeting_countable_set dis tc).
  move=> A ga; have [x [zx ->]] := sub A ga.
  have [t [tt near]] := @metric_dense_point_near R X T dense x (r x) (@rp _ zx).
  by exists t; split=> //; exact (ltW near).
exists (centre @` G); split.
- by move=> y [A ga <-]; exact (repr A (sub A ga)).1.
- exact (sub_countable (card_image_le centre G) gc).
- move=> x y [A ga <-] [C gC <-] ne.
  have ac : A <> C by move=> eqn; apply: ne; rewrite eqn.
  rewrite -(repr A (sub A ga)).2 -(repr C (sub C gC)).2.
  exact (weighted_selection_disjoint chosen ga gC ac).
move=> x zx.
have fb : F (B x (r x)) by exists x.
have [A [ga [meet cmp]]] := @weighted_selection_dominates R X F d 2 G
  chosen (B x (r x)) fb.
have [zy eqn] := repr A (sub A ga).
rewrite eqn in meet cmp.
rewrite /d (aer_charge_diameter zx) (aer_charge_diameter zy) in cmp.
have le : r x <= 2* r (centre A) by move: cmp; lra.
exists (centre A); split.
- by exists A.
- exact le.
have [z [bx by0]] : exists z, (B x (r x) `&` B (centre A) (r (centre A))) z.
  apply: contrapT=> none; apply: meet; apply/seteqP; split=> z.
  - by move=> h; exfalso; apply: none; exists z.
  by move=> [].
have tri := metric_triangle (centre A) z x.
rewrite (metric_sym z x) in tri.
apply: le_trans (le_trans tri (lerD by0 bx)) _.
by move: le; lra.
Qed.
End ChargeSelection.
