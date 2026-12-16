(** Menne (2010), proof of Lemma 3.12(1), p. 388. A ball
    whose centre lies in one affine comparison plane cuts a disk
    from a parallel plane. Its radius is determined by the normal
    separation of the two planes. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HausdorffMeasure EuclideanBallVolume RealPower MetricClosedBalls CoveringFamilyUP.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardOrthogonalComplement
  AllardLocalVarifoldSimilarity.
From Menne2010 Require Import StationaryLayerBallVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerParallelDisks.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation H := (@hausdorff_measure R X k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation Q := (orthogonal_projector_perp P).
Local Notation L y := [set z : X | P (z-y) = z-y].
Local Notation B y r := (@metric_open_ball R X y r).
Local Notation K y r := (@metric_closed_ball R X y r).

Lemma menne_3_12_parallel_plane_normal_coordinate (y z : X) : L y z <-> Q z = Q y.
Proof.
have linear_sub : Q (z-y) = Q z-Q y.
  by rewrite -(hom_as_linearE Q) linearB !hom_as_linearE.
have kernel : Q (z-y) = 0 <-> P (z-y) = z-y.
  rewrite orthogonal_projector_perpE.
  by split=> /eqP h; apply/eqP; move: h; rewrite subr_eq0 eq_sym.
change (P (z-y) = z-y <-> Q z = Q y).
rewrite -kernel linear_sub.
by split=> /eqP equal; apply/eqP; move: equal; rewrite subr_eq0.
Qed.

Theorem menne_3_12_parallel_disk_volume (x y : X) (r : R) :
  (0 < k)%N -> 0 < r ->
  let d := N (Q (y-x)) in
  [ /\ H (L y `&` K x r) = (omega * (if d <= r then real_power (r^+2-d^+2) (k%:R/2) else 0))%:E &
    H (L y `&` B x r) = (omega * (if d < r then real_power (r^+2-d^+2) (k%:R/2) else 0))%:E ].
Proof.
move=> k0 r0 d.
pose tau (z : X) : X := z+x.
pose tau_inv (z : X) : X := z-x.
have inv_l : cancel tau tau_inv by move=> z; rewrite /tau /tau_inv addrK.
have inv_r : cancel tau_inv tau by move=> z; rewrite /tau /tau_inv subrK.
have distance z w : mdist (tau z) (tau w) = mdist z w.
  by rewrite !inner_metric_distanceE /tau opprD addrACA addrN addr0.
have centre z : mdist x (tau z) = mdist (0:X) z.
  have zero : tau 0 = x by rewrite /tau add0r.
  by rewrite -{1}zero distance.
have kernel : P (Q (y-x)) = 0 := orthogonal_projector_perp_annihilates (projection_grassmannP T) _.
have plane z : L y (tau z) <-> L (Q (y-x)) z.
  rewrite !menne_3_12_parallel_plane_normal_coordinate
    (orthogonal_projector_perp_idempotent (projection_grassmannP T)).
  have subtract : Q (y-x) = Q y-Q x by rewrite -(hom_as_linearE Q) linearB !hom_as_linearE.
  rewrite /tau -(hom_as_linearE Q) linearD !hom_as_linearE subtract.
  by split=> equal; [rewrite -equal addrK | rewrite equal subrK].
have transport (test : R -> Prop) : tau @` (L (Q (y-x)) `&` [set z : X | test (mdist (0:X) z)]) =
    L y `&` [set z : X | test (mdist x z)].
  apply/seteqP; split=> z.
  - move=> [w [Lw in_test] <-]; split; first exact: (plane w).2 Lw.
    by rewrite /mkset centre.
  - move=> [Lz in_test]; exists (tau_inv z); last exact: inv_r.
    split; first by apply/(plane (tau_inv z)); rewrite inv_r.
    by rewrite /mkset -centre inv_r.
have volumes := @menne_3_7_stationary_layer_ball_volume R n k T (Q (y-x)) r k0 kernel r0.
have unchanged A : H (tau @` A) = H A.
  have equal := @allard_hausdorff_similarity R X tau tau_inv 1 k ltr01 inv_l inv_r
    (fun z w => ltac:(by rewrite mul1r distance)) A.
  by rewrite expr1n mul1e in equal.
split.
- rewrite -(transport (fun p => p <= r)) unchanged.
  exact: volumes.1.
- rewrite -(transport (fun p => p < r)) unchanged.
  exact: volumes.2.
Qed.

End MultilayerParallelDisks.
