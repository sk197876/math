(** Kolasiński, Lemma 10.7. On the small ball, the nearest
    point of the comparison submanifold lies in its graph
    patch. Its horizontal and vertical displacements give
    the bound on the height over the original base point. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  Hom Bilinear HilbertFormCompactness MetricClosedBalls InnerNearestUP.
From Allard Require Import AllardGrassmann.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From MK2 Require Import Section8LemmaSetting.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayApproximateHeight.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (M : set (X n)) (v : X m -> X l) (s L : R).
Local Notation foot := (@federer1959_nearest_point R n M).
Local Notation distance := (@federer1959_distance R n M).
Local Notation D x := (N m x < 3*s/2).

Theorem mk2_10_7_vertical_height_from_graph_distance :
  0 < s -> 0 <= L -> mk2_8_2_projections T p q ->
  (forall x y, D x -> D y -> N l (v x-v y) <= L*N m (x-y)) ->
  (forall y, M y -> D (p y) -> q y = v (p y)) ->
  forall z, metric_closed_ball (0:X n) s z -> federer1959_unp M z -> D (p (foot z)) ->
    ((N l (q z-v (p z)))%:E <= (1+L)%:E*distance z)%E.
Proof.
move=> s0 L0 frame lipschitz graph z close_z unp near_foot.
have project := mk2_8_2_projections_menne frame.
have norms w : N m (p w) <= N n w /\ N l (q w) <= N n w.
  have [_ _ squares] := menne_projection_norms project w.
  split.
  - have h : (N m (p w))^+2 <= (N n w)^+2 by rewrite squares lerDl sqr_ge0.
    by move: h; rewrite ler_pXn2r ?nnegrE ?inner_norm_nonnegative.
  have h : (N l (q w))^+2 <= (N n w)^+2 by rewrite squares lerDr sqr_ge0.
  by move: h; rewrite ler_pXn2r ?nnegrE ?inner_norm_nonnegative.
have size_z : N n z <= s.
  by move: close_z; rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
have near_z : D (p z).
  apply: le_lt_trans (le_trans (norms z).1 size_z) _.
  by rewrite ltr_pdivlMr ?ltr0n // (mulrC s) ltr_pM2r // ltr_nat.
have nearest := (federer1959_nearest_point_specification unp).1.
have member := inner_nearest_member_law nearest.
have equal := (@federer1959_distance_nearest R n M z (foot z) member).2 nearest.
have vertical := (norms (z-foot z)).2.
have horizontal := (norms (z-foot z)).1.
rewrite (linB (hom_linear q)) (graph _ member near_foot) in vertical.
rewrite (linB (hom_linear p)) in horizontal.
have px : N m (p (foot z)-p z) = N m (p z-p (foot z)) by rewrite -opprB inner_normN.
have lip_bound : N l (v (p (foot z))-v (p z)) <= L*N n (z-foot z).
  apply: le_trans (lipschitz _ _ near_foot near_z) _.
  rewrite px; exact: (@ler_wpM2l R L L0 _ _ horizontal).
have bound := lerD vertical lip_bound.
have identity : q z-v (p z) = (q z-v (p (foot z)))+(v (p (foot z))-v (p z)).
  by rewrite addrA subrK.
rewrite equal -EFinM lee_fin mulrDl mul1r.
rewrite identity; exact: le_trans (inner_norm_triangle (IP l) _ _) bound.
Qed.

End DecayApproximateHeight.
