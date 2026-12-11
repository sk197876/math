(** Allard (1972), proof of 5.3, p. 450, with 2.8(5).
    For a centre in a plane, translate the disk to
    the origin within that plane. Every relatively open
    neighbourhood of a plane point has positive mass. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom TensorUP EuclideanBallVolume CoveringFamilyUP HausdorffMeasure HausdorffIsometricBijection
  MeasureUP MeasureBasic.
From Allard Require Import AllardGrassmann AllardPlaneDiskVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PlaneDiskAtCentre.
Variables (R : realType) (n k : nat) (T : projection_grassmann R n k).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation P := (set_val T : Hom E E).
Local Notation F := [set x : X | P x = x].
Local Notation H := (@hausdorff_measure R X k).
Local Notation B := (@metric_open_ball R X).

Lemma allard_plane_open_disk_at_centre (a : X) (r : R) : F a -> 0 < r ->
  H (F `&` B a r) = (euclidean_unit_ball_volume R k*r^+k)%:E.
Proof.
move=> Fa r0.
pose t (x : X) : X := a+x.
pose s (x : X) : X := x-a.
have st : cancel t s.
  by move=> x; change ((a+x)-a=x); rewrite [a+x]addrC addrK.
have ts : cancel s t.
  by move=> x; change (a+(x-a)=x); rewrite [a+(x-a)]addrC subrK.
have isometry (x y : X) : mdist (t x) (t y) = mdist x y.
  by rewrite !inner_metric_distanceE /t opprD addrACA subrr add0r.
have fixed x : F (t x) <-> F x.
  change (P (a+x) = a+x <-> P x = x).
  have on_a : P a = a := Fa.
  rewrite linearD; change (P a+P x = a+x <-> P x = x).
  rewrite on_a; split; first exact: (addrI a).
  by move=> ->.
have translated : t @` (F `&` B 0 r) = F `&` B a r.
  apply/seteqP; split=> z.
  - move=> [x [Fx in_B] <-]; split; first exact: (fixed x).2 Fx.
    by change (is_true (mdist a (t x) < r)); rewrite -[a in mdist a _]addr0 -/(t 0) isometry.
  - move=> [Fz in_B]; exists (s z); last exact: ts.
    split; first by apply/(fixed (s z)); rewrite ts.
    change (is_true (mdist (0:X) (s z) < r)).
    have t0 : t 0 = a by rewrite /t addr0.
    by rewrite -isometry t0 ts.
rewrite -translated (@hausdorff_bijective_isometry_invariance R X X t s st ts isometry).
exact: (allard_plane_disk_volume T r0).1.
Qed.

Lemma allard_plane_open_neighbourhood_positive (G : set X) (a : X) :
  open G -> F a -> G a -> (0 < H (F `&` G))%E.
Proof.
move=> open_G Fa Ga.
have [r r0 small] := (metricType_numDomainType.nbhs_mdistP a G).1
  (open_nbhs_nbhs (conj open_G Ga)).
have included : F `&` B a r `<=` F `&` G by move=> x [Fx Bx]; split=> //; exact: small.
apply: lt_le_trans (measure_mono (@hausdorff_measure_is_measure R X k) included).
by rewrite (allard_plane_open_disk_at_centre Fa r0) lte_fin mulr_gt0
  ?(euclidean_unit_ball_volumeE R k).2 ?exprn_gt0.
Qed.

End PlaneDiskAtCentre.
