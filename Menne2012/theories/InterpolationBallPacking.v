(** Menne (2012), proof of Lemma 6.3, p. 38. Each selected inset
    contains an open ball of radius rho/4 by 6.2. The insets whose
    larger intersections meet a fixed one lie in the ball of radius
    3*rho. Disjoint additivity gives the printed overlap bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  CoveringFamilyUP MetricClosedBalls EuclideanBallVolume EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  TopologicalBorel MeasureUP MeasureBasic MeasureFiniteAdditivity.
From Menne2012 Require Import InterpolationBallIntersection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationBallPacking.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation U x r := (@metric_open_ball R X x r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Variables (a x : X) (r rho : R).
Local Notation E b t := (U a r `&` U b t).

Theorem menne_6_3_inset_overlap_bound (S : {fset X}) :
  0 < rho <= 2*r ->
  (forall b, b \in S -> U a r b) ->
  (forall b, b \in S -> exists y, E x rho y /\ E b rho y) ->
  (forall b c, b \in S -> c \in S -> b != c -> forall y, E b (rho/2) y -> E c (rho/2) y -> False) ->
  (#|`S| <= 2 ^ (4 * m))%N.
Proof.
move=> /[dup] rho_range /andP[rho0 rho_r] inside meets disjoint.
have volume b t : 0 < t -> Leb (U b t) = (omega*t^+m)%:E.
  move=> t0; have equal : U b t = [set y : X | `|y-b| < t].
    by apply/seteqP; split=> y; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite equal euclidean_ball_measure.
have rho_half0 : 0 < rho/2 by rewrite divr_gt0 ?ltr0n.
have rho_half_le : rho/2 <= rho by rewrite ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl (ltW rho0).
have contained : (\bigcup_(b in [set` S]) E b (rho/2)) `<=` U x (3*rho).
  move=> y [b Sb [_ by']].
  have [z [[_ xz] [_ bz]]] := meets b Sb.
  have xb : mdist x b < rho+rho.
    apply: le_lt_trans (metric_triangle x z b) _.
    by rewrite (metric_sym z b); exact: ltrD xz bz.
  have yb : mdist b y < rho := lt_le_trans by' rho_half_le.
  have yx := le_lt_trans (metric_triangle x b y) (ltrD xb yb).
  have radius : (rho+rho)+rho = 3*rho by ring.
  by move: yx; rewrite radius.
have lower b : b \in S -> ((omega*(rho/4)^+m)%:E <= Leb (E b (rho/2)))%E.
  move=> Sb; pose c := menne_6_2_centre a b (rho/2) : X.
  have sub := @menne_6_2_ball_intersection R m a b r (rho/2)
    (andb_true_intro (conj rho_half0 (le_trans rho_half_le rho_r))) (inside b Sb).
  have radius : (rho/2)/2 = rho/4 by field.
  rewrite -radius -(volume c _ (divr_gt0 rho_half0 (ltr0n R 2))).
  exact: (@measure_mono R X Leb LM (U c ((rho/2)/2)) (E b (rho/2)) sub).
have measured b : measure_measurable Leb (E b (rho/2)).
  apply: euclidean_borel_measurable; apply: open_borel_set.
  exact: openI (metric_open_ball_open a r) (metric_open_ball_open b (rho/2)).
have sum_lower : (\sum_(b <- S) (omega*(rho/4)^+m)%:E <= \sum_(b <- S) Leb (E b (rho/2)))%E.
  rewrite !big_seq_fsetE; apply: lee_sum=> b _.
  exact: (lower (val b) (valP b)).
have sum_upper : (\sum_(b <- S) Leb (E b (rho/2)) <= Leb (U x (3*rho)))%E.
  rewrite -(@measure_finite_disjoint_additivity R X X Leb LM (fun b => E b (rho/2)) S
    (fun b _ => measured b) disjoint).
  exact (@measure_mono R X Leb LM _ (U x (3*rho)) contained).
have count_bound := le_trans sum_lower sum_upper.
have rho4_0 : 0 < rho/4 by rewrite divr_gt0 ?ltr0n.
have mass0 : 0 < omega*(rho/4)^+m := mulr_gt0 (@euclidean_unit_ball_volumeE R m).2 (exprn_gt0 m rho4_0).
have radius_scale : 3*rho = 12*(rho/4) by field.
have constant_sum : (\sum_(b <- S) (omega*(rho/4)^+m)%:E)%E =
    ((#|`S|)%:R * (omega*(rho/4)^+m))%:E.
  rewrite sumEFin big_seq_fsetE sumr_const cardT cardfE cardE.
  exact (congr1 (@EFin R) (esym (mulr_natl (omega*(rho/4)^+m) _))).
have volume_scaled : omega*(3*rho)^+m = (12:R)^+m*(omega*(rho/4)^+m).
  by rewrite radius_scale exprMn mulrCA.
have rho3_0 : 0 < 3*rho by rewrite mulr_gt0 ?ltr0n.
rewrite constant_sum (volume x _ rho3_0) lee_fin volume_scaled in count_bound.
have count_le : ((#|`S|)%:R : R) <= (12:R)^+m.
  by move: count_bound; rewrite (ler_pM2r mass0).
have le12 : (#|`S| <= 12^m)%N by move: count_le; rewrite -natrX ler_nat.
have power_order : (12:R)^+m <= (16:R)^+m.
  have compare : (12:R) <= 16 by rewrite ler_nat.
  exact: (lerXn2r m (ler0n R 12) (ler0n R 16) compare).
have exp_order : (12^m <= 16^m)%N by move: power_order; rewrite -!natrX ler_nat.
by rewrite expnM; exact: leq_trans le12 exp_order.
Qed.

End InterpolationBallPacking.
