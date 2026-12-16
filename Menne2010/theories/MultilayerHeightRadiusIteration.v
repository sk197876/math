(** Menne (2010), proof of Lemma 3.12(1)–(2), pp. 386–388.
    The closed-ball upper bound becomes the cone upper bound
    at the new radius with zero offset. The successive
    radii permit the distance of the additional point to be
    normalised to the printed interval. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology
  normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric EuclideanBallVolume
  CoveringFamilyUP MetricClosedBalls MeasureUP MeasureBasic.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultilayerStatements.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightRadiusIteration.
Variable R : realType.

Lemma menne_3_12_distance_radius (lambda t h : R) :
  0 < lambda < 1 -> 0 < t -> 0 < h <= lambda*t/2 ->
  exists j : nat, lambda^+2*(lambda^+j*t)/2 <= h <= lambda*(lambda^+j*t)/2.
Proof.
move=> /andP[lambda0 lambda1] t0 /andP[h0 ht].
pose a j := lambda^+j*t.
pose b j := a j/2.
have next j : b j.+1 = lambda*b j by rewrite /b /a exprS !mulrA.
have next2 j : b j.+2 = lambda^+2*b j by rewrite !next expr2 mulrA.
have b0 j : 0 < b j by rewrite /b /a divr_gt0 ?mulr_gt0 ?exprn_gt0 ?ltr0n.
have base : h <= b 1 by rewrite next /b /a expr0 mul1r mulrA.
have found j : b j.+2 <= h -> exists k : nat, b k.+2 <= h <= b k.+1.
  elim: j=> [|j ih] lower; first by exists 0%N; rewrite lower base.
  case: (leP (b j.+2) h)=> near; first exact: ih near.
  by exists j.+1; rewrite lower (ltW near).
have norm_lambda : `|lambda| < 1 by rewrite ger0_norm ?ltW.
have powers : (fun j : nat => (lambda^+j : R^o)) @ \oo --> 0 := cvg_expr norm_lambda.
have t_half0 : 0 < t/2 by rewrite divr_gt0 ?ltr0n.
have ratio0 : 0 < h/(t/2) by rewrite divr_gt0.
have [j _ close] := (@cvgrPdist_lt R R^o _ _ _ (fun j : nat => lambda^+j) 0).1 powers (h/(t/2)) ratio0.
have near : b j < h.
  rewrite /b /a -mulrA -ltr_pdivlMr //.
  have bound := close j (leqnn j).
  change (is_true (`|0-lambda^+j| < h/(t/2))) in bound.
  by move: bound; rewrite sub0r normrN ger0_norm ?exprn_ge0 ?ltW.
have index : b j.+2 <= h.
  apply: le_trans _ (ltW near); rewrite next2 -[leRHS](mul1r (b j)) ler_pM2r //.
  by rewrite -(@expr1n R 2) (ler_sqr (ltW lambda0) ler01) ltW.
have [k bounds] := found j index.
exists k; by move: bounds; rewrite next2 next /b /a !mulrA.
Qed.

Theorem menne_3_12_zero_offset_cone_bound (k l Q : nat) (delta1 delta2 s t : R)
    (T : projection_grassmann R (k+l) k) (Xs : set (inner_metric_space (@euclidean_inner_productP R (k+l))))
    (mu : set (inner_metric_space (@euclidean_inner_productP R (k+l))) -> \bar R) :
  is_measure mu -> 0 < t -> delta1+delta2 <= 1 ->
  (mu (\bigcup_(x in Xs) metric_closed_ball x t) <=
    ((Q%:R+delta1) * euclidean_unit_ball_volume R k*t^+k)%:E)%E ->
  (mu (\bigcup_(x in Xs) @menne_cone_part R k l T s x x t) <=
    ((Q%:R+1-delta2) * euclidean_unit_ball_volume R k*t^+k)%:E)%E.
Proof.
move=> measure_mu t0 cap upper.
apply: le_trans _ (le_trans upper _).
- apply: (measure_mono measure_mu)=> y [x Xx [close _]].
  by exists x=> //; exact: ltW close.
- rewrite lee_fin -!mulrA.
  apply: (@ler_wpM2r R _ (mulr_ge0 (ltW (@euclidean_unit_ball_volumeE R k).2) (exprn_ge0 _ (ltW t0)))).
  lra.
Qed.

End MultilayerHeightRadiusIteration.
