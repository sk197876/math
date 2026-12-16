(** Menne (2012), proof of Lemma 5.7(7), p. 32.
    Apply Federer 2.8.4–2.8.5 to a bounded-radius family of closed
    balls covering the density points of the short-fibre set.
    The balls need only contain the points being covered.
    Their centres are the shifted centres chosen in the proof. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology lra.
From Federer Require Import MetricClosedBalls CoveringFamilyUP CoveringFamilyLaws
  DiametricRegularityUP DiameterWeightLaws WeightedCoverSelectionUP
  WeightedCoverSelection WeightedEnlargements BallEnlargementBound
  DisjointDenseBallFamilies SeparableClosedCover MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity NonnegativeSum NonnegativeSumScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section FivefoldDefectCover.
Variables (R : realType) (X : metricType R).
Local Notation Ball := (@metric_closed_ball R X).
Variables (mu nu : set X -> \bar R).
Variables (D W : set X) (F : set (set X)) (rmax C : R).

Theorem menne_fivefold_defect_cover :
  is_measure mu -> is_measure nu -> (0 <= C)%R ->
  (exists T : set X, countable T /\ dense T) ->
  (forall B, F B -> exists x r, (0 < r <= rmax)%R /\ B = Ball x r) ->
  D `<=` \bigcup_(B in F) B ->
  (forall x r, F (Ball x r) -> Ball x r `<=` W /\
    measure_measurable nu (Ball x r) /\ mu (Ball x (5*r)%R) <= C%:E * nu (Ball x r)) ->
  mu D <= C%:E * nu W.
Proof.
move=> hmu hnu hC [T [count_T dense_T]] balls cover_D cost.
have bounded B : F B -> metric_set_bounded B.
  move=> /balls [x [r [/andP [hr _] ->]]].
  exact: (@covering_closed_ball_bounded R X x r (ltW hr)).
have [w hw] := real_diameter_weight_exists bounded.
have nonempty B : F B -> B <> set0.
  move=> /balls [x [r [/andP [hr _] ->]]] empty.
  have hx : Ball x r x by rewrite /metric_closed_ball /= mdistxx; exact: ltW hr.
  by rewrite empty in hx.
have w_nonnegative B : F B -> (0 <= w B)%R.
  exact: (@diameter_weight_nonnegative R X F w hw B).
have w_bounded : exists bound, forall B, F B -> (w B <= bound)%R.
  exists (rmax+rmax)%R=> B hB.
  have [x [r [/andP [hr top_r] e]]] := balls B hB.
  rewrite e in hB *.
  exact: (le_trans (diameter_weight_ball_bound hw hB (ltW hr)) (lerD top_r top_r)).
have tau : (1 < 2 :> R)%R by rewrite ltr1n.
pose G := weighted_cover_selection nonempty w_nonnegative w_bounded tau.
have hG := weighted_cover_selection_specification nonempty w_nonnegative w_bounded tau.
have sub_GF := weighted_selection_members hG.
have count_G : countable G.
  apply: (disjoint_family_meeting_countable_set (weighted_selection_disjoint hG) count_T).
  move=> B in_G; have [x [r [/andP [hr _] ->]]] := balls B (sub_GF B in_G).
  have [t [in_T near_x]] := @metric_dense_point_near R X T dense_T x r hr.
  exists t; by split=> //; exact: ltW near_x.
have selected B : G B -> exists x r, (0 < r <= rmax)%R /\ B = Ball x r.
  by move=> h; exact: balls B (sub_GF B h).
have big_cover : D `<=` \bigcup_(B in G) weighted_enlargement F w 2 B.
  move=> x hx.
  exact: (@weighted_selection_enlargement_cover R X F w 2 G hG x
    (cover_D x hx)).
apply: le_trans (@measure_indexed_cover R X _ mu hmu D G _ count_G big_cover) _.
apply: le_trans (_ : nonnegative_sum G _ <= nonnegative_sum G (fun B => C%:E * nu B)) _.
  apply: nonnegative_sum_mono=> B in_G.
  have [x [r [/andP [hr _] e]]] := selected B in_G.
  have in_F : F (Ball x r) by rewrite -e; exact: sub_GF B in_G.
  rewrite e.
  apply: le_trans _ (cost x r in_F).2.2.
  apply: (@measure_mono R X mu hmu).
  have enlarge := diameter_enlargement_ball_bound hw (ler0n R 2) in_F (ltW hr).
  have eq_scale : ((1+2*2)*r = 5*r)%R by lra.
  by rewrite eq_scale in enlarge.
rewrite (@nonnegative_sum_scale R _ G nu C hC
  (fun B _ => measure_nonnegative hnu B)).
apply: lee_wpmul2l; first by rewrite lee_fin.
have union_measure : nu (\bigcup_(B in G) B) = nonnegative_sum G nu.
  apply: (@measure_countable_disjoint_additivity R X _ nu hnu G idfun count_G).
  - move=> B in_G; have [x [r [_ e]]] := selected B in_G.
    have in_F : F (Ball x r) by rewrite -e; exact: sub_GF B in_G.
    by rewrite e; exact: (cost x r in_F).2.1.
  - move=> B B' hB hB' /eqP ne x hx hx'.
    have both : (B `&` B') x by split.
    by rewrite (weighted_selection_disjoint hG hB hB' ne) in both.
rewrite -union_measure; apply: (@measure_mono R X nu hnu)=> x [B in_G in_B].
have [a [r [_ e]]] := selected B in_G.
have in_F : F (Ball a r) by rewrite -e; exact: sub_GF B in_G.
apply: (cost a r in_F).1.
by rewrite -e.
Qed.

End FivefoldDefectCover.
