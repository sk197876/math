(** Menne (2010), proof of Theorem 2.5(1), p. 375.
    The closure of a Lipschitz multivalued graph is used over the
    closure of its domain. Completeness follows by putting the
    atoms of a Cauchy tail into a compact subset of the target. *)
From mathcomp Require Import all_boot all_order all_algebra perm boolp
  classical_sets reals topology.
From Federer Require Import MetricClosedBalls FiniteCoordinateNormOrder
  CompleteMetricUP CompactCauchyLimits.
From Menne2010 Require Import MultiplePoints MatchingMetric SheetSeparation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompleteMatching.
Variables (R : realType) (V : metricType R) (Q : nat).
Local Notation P := (prod_topology (fun _ : 'I_Q => V)).
Local Notation M := [the metricType R of menne_multiple_point_space V Q].

Definition menne_point_from_coordinates (a : P) : M :=
  menne_qpoint_of_tuple [tuple a i | i < Q].

Lemma menne_point_from_coordinates_continuous :
  continuous menne_point_from_coordinates.
Proof.
move=> a.
apply: (proj2 (@cvg_ballP R M P (nbhs a) (nbhs_filter a)
  menne_point_from_coordinates (menne_point_from_coordinates a)))=> e he.
pose c := Num.sqrt (Q%:R : R).
have hc : 0 <= c := sqrtr_ge0 _.
have denom : 0 < c + 1 by have := ler_ltD hc ltr01; rewrite add0r.
pose d := e / (c + 1).
have hd : 0 < d by rewrite /d divr_gt0.
have coordinate i : \forall b \near a, mdist (a i) (b i) < d.
  pose pi (b : P) := b i.
  have hi : continuous (pi : P -> V) :=
    @proj_continuous [the eqType of 'I_Q] (fun _ => (V : topologicalType)) i.
  have bound := @cvg_ball R V P (nbhs a) (nbhs_filter a) pi
    (a i) (hi a) d hd.
  by apply: filterS bound=> b; rewrite ballEmdist.
have coordinate_bound := @filter_forall P [the finType of 'I_Q]
  (fun i b => mdist (a i) (b i) < d) (nbhs a) (nbhs_filter a) coordinate.
apply: filterS coordinate_bound => b hb.
rewrite ballEmdist /=.
change (menne_matching_distance (menne_point_from_coordinates a)
  (menne_point_from_coordinates b) < e).
rewrite /menne_point_from_coordinates menne_matching_distanceE.
apply: le_lt_trans (menne_tuple_distance_le _ _ 1%g) _.
rewrite /menne_matching_length.
under eq_bigr do rewrite !tnth_mktuple perm1.
have bound i : 0 <= mdist (a i) (b i) <= d
  by rewrite mdist_ge0; exact: ltW (hb i).
apply: le_lt_trans (finite_nonnegative_coordinate_norm_mono bound) _.
rewrite sumr_const card_ord -[d ^+ 2 *+ Q]mulr_natr [d ^+ 2 * _]mulrC.
rewrite sqrtrM ?ler0n // sqrtr_sqr ger0_norm ?ltW // -/c.
rewrite /d mulrA ltr_pdivrMr // [c * e]mulrC (ltr_pM2l he).
by rewrite ltrDl ltr01.
Qed.

Lemma menne_qpoints_supported_compact (K : set V) :
  compact K -> compact [set A : M | menne_qpoint_support A `<=` K].
Proof.
move=> hK.
pose KQ : set P := [set a | forall i, K (a i)].
have compact_KQ : compact KQ := @tychonoff _ _ (fun _ => K) (fun _ => hK).
have e : [set A : M | menne_qpoint_support A `<=` K]
    = menne_point_from_coordinates @` KQ.
  apply/seteqP; split=> A.
  - move=> support_A.
    exists (fun i => tnth (menne_qpoint_atoms A) i); last first.
      rewrite /menne_point_from_coordinates.
      have tuple_key : [tuple tnth (menne_qpoint_atoms A) i | i < Q]
          = menne_qpoint_atoms A.
        by apply: eq_from_tnth=> i; rewrite tnth_mktuple.
      by rewrite tuple_key menne_qpoint_atomsK.
    move=> i; apply: support_A.
    rewrite -{1}(menne_qpoint_atomsK A).
    by apply/menne_qpoint_supportE; exact: mem_tnth.
  - move=> [a ha <-] y.
    move/menne_qpoint_supportE/tnthP=> [i ->].
    by rewrite tnth_mktuple; exact: ha i.
rewrite e.
exact: continuous_compact
  (continuous_subspaceT menne_point_from_coordinates_continuous) compact_KQ.
Qed.

Theorem menne_multiple_point_space_complete (o : V) :
  (forall (v : V) (r : R), compact (metric_closed_ball v r)) ->
  is_complete_metric_space M.
Proof.
move=> compact_balls F PF cauchy_F.
have /cauchyP := cauchy_F.
move=> /(_ 1 ltr01) [A near_A].
pose a := menne_qpoint_atoms A.
pose r := 1 + \sum_i mdist o (tnth a i).
pose K := metric_closed_ball o r.
have near_K : F [set B : M | menne_qpoint_support B `<=` K].
  apply: filterS near_A=> B near_B y hy.
  have [x hx hxy] := menne_qpoint_support_match A hy.
  have hAB : menne_matching_distance A B < 1.
    by move: near_B; rewrite ballEmdist.
  have hx' : menne_qpoint_support (menne_qpoint_of_tuple a) x.
    by rewrite menne_qpoint_atomsK.
  have /menne_qpoint_supportE/tnthP [i eq_x] := hx'.
  have hxbound : mdist o x <= \sum_j mdist o (tnth a j).
    rewrite eq_x (bigD1 i) //= lerDl.
    by apply: sumr_ge0=> j _; exact: mdist_ge0.
  have hyx : mdist x y <= 1 := le_trans hxy (ltW hAB).
  rewrite /K /r /metric_closed_ball /= [1 + _]addrC.
  exact: le_trans (metric_triangle o x y) (lerD hxbound hyx).
have complete_K := menne_qpoints_supported_compact (compact_balls o r).
have [x [_ limit_x]] := @compact_cauchy_filter_limit R M _ F PF
  complete_K near_K cauchy_F.
by exists x.
Qed.

End CompleteMatching.
