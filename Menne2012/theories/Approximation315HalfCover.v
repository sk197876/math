(** Menne (2010), proof of Lemma 3.15(6), p. 396, and Menne
    (2012), proof of Lemma 5.7(8), p. 33. Select countably many
    disjoint balanced balls. Each meets the full-fibre set and their
    enlarged balls cover the base outside its closure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal topology.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  EuclideanLebesgueDimensions EuclideanBallVolume CoveringFamilyUP MeasureUP MeasureBasic.
From Menne2012 Require Import ShiftedDefectBalls Approximation315BallSelection Approximation315HalfBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HalfCover.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation alpha := (euclidean_unit_ball_volume R n).
Local Notation B := (@metric_closed_ball R X).
Variables (a : X) (r u : R) (Y : set X).
Local Notation base := (B a r).

Theorem menne_3_15_disjoint_half_cover :
  0 < r -> 0 < u <= 1 -> measure_measurable L Y ->
  (L (base `\` Y) <= ((1/2)*alpha*(u*r)^+n)%:E)%E ->
  exists (I : set (set X)) (center pick : set X -> X) (s : set X -> R),
    let enlarged := fun i => B (center i) (5*s i) `&` base in
    countable I /\
    (forall i, I i -> 0 < s i <= u*r /\ i = B (center i) (s i) /\ i `<=` base /\
      L (i `&` Y) = L (i `\` Y) /\ (i `&` Y) (pick i)) /\
    (forall i j, I i -> I j -> i <> j -> i `&` j = set0) /\
    (base `\` closure Y) `<=` \bigcup_(i in I) enlarged i.
Proof.
move=> r0 u_range meas_Y defect.
pose valid (i : set X) (c y : X) (s : R) :=
  0 < s <= u*r /\ i = B c s /\ i `<=` base /\ L (i `&` Y) = L (i `\` Y) /\ (i `&` Y) y.
pose family := [set i | exists c y s, valid i c y s].
have cover : (base `\` closure Y) `<=` \bigcup_(i in family) i.
  move=> z [z_base not_closure].
  have [t [/andP [t0 tu] [z_B [B_base [balanced positive]]]]] :=
    @menne_3_15_half_ball R n a z r u Y r0 u_range z_base not_closure meas_Y defect.
  pose c := (z+t*:(a-z) : X).
  pose T := B c (t*r).
  have [y hy] : exists y, (T `&` Y) y.
    apply: contrapT=> empty.
    have emptyE : T `&` Y = set0.
      by apply/seteqP; split=> x hx; [exfalso; apply: empty; exists x |].
    change (is_true (0 < L (T `&` Y))%E) in positive.
    by move: positive; rewrite emptyE (measure_empty (@euclidean_lebesgue_is_measure R n)) ltxx.
  exists T; last exact: z_B.
  exists c,y,(t*r); split=> //.
  by rewrite mulr_gt0 ?ler_pM2r.
have choice_ball i : exists w : X * X * R, family i -> valid i w.1.1 w.1.2 w.2.
  have [hf|nf] := pselect (family i); last by exists (0,0,0).
  by have [c [y [s hs]]] := hf; exists (c,y,s).
have [w w_law] := choice choice_ball.
pose center i := (w i).1.1.
pose pick i := (w i).1.2.
pose s i := (w i).2.
have radius i : family i -> 0 < s i <= u*r := fun hi => (w_law i hi).1.
have rep i : family i -> i = B (center i) (s i) := fun hi => (w_law i hi).2.1.
have [I [members [count_I [disjoint enlarged]]]] :=
  @menne_3_15_disjoint_fivefold_balls R n family center s (u*r)
    (fun i hi => (andP (radius i hi)).1) (fun i hi => (andP (radius i hi)).2) rep.
exists I,center,pick,s; split=> //; split; first by move=> i hi; exact: (w_law i (members i hi)).
split=> // z hz.
have [i hi hnear] := enlarged z (cover z hz).
by exists i=> //; split=> //; exact: hz.1.
Qed.

End HalfCover.
