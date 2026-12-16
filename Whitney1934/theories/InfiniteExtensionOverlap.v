(** Whitney (1934), §12, pp. 71–73. The truncation orders
    used in the active partition terms tend uniformly to
    infinity at a boundary point. Use Federer's ball cover
    in place of the cubical cover. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  InnerNearestUP FedererCoverRadius LipschitzRadiusOverlap EuclideanPartitionBallCoverUP
  WhitneyOverlapGeometry.
From Whitney1934 Require Import InfiniteExtensionTruncation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfiniteExtensionOverlap.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Variable A : set X.
Hypotheses (closed_A : closed A) (nonempty_A : A !=set0).
Variable xi : X -> X.
Hypothesis nearest : forall x, is_inner_nearest IP x A (xi x).
Local Notation Phi := ([set (~` A : set X)]).
Local Notation U := (\bigcup_(T in Phi) T).
Local Notation h := (federer_cover_radius Phi).
Variable S : set X.
Hypothesis cover : is_federer_partition_ball_cover Phi S.
Local Notation overlap x := (lipschitz_radius_overlap S h 10 10 x).
Local Notation dist x := (N (x-xi x)).

Theorem whitney_12_truncation_on_overlap (C : nat -> R) : (forall p, 0 <= C p) ->
  exists order : R -> nat, forall p, exists delta : R, 0 < delta /\
    forall a x s, A a -> U x -> N (x-a) < delta -> overlap x s ->
      [ /\ (p <= order (dist s))%N,
        C (order (dist s))*dist s < ((2:R)^+(order (dist s)))^-1,
        0 < dist s <= 3*dist x &
        N (x-xi s) <= 5*dist x ].
Proof.
move=> C0.
have [scales [order [positive [band [small eventually]]]]] :=
  @whitney_12_infinite_extension_truncation R C C0.
exists order=> p.
pose delta := Num.min (1/4) (Num.min (scales p) (scales 0%N)/3).
have delta0 : 0 < delta.
  rewrite /delta lt_min; apply/andP; split; first lra.
  by apply: divr_gt0; rewrite ?lt_min ?positive ?ltr0n.
exists delta; split=> // a x s Aa Ux close active.
move: close; rewrite /delta lt_min=> /andP[close_quarter close_scale].
have [_ [near [rx _]]] := @whitney_nearest_geometry R m A nonempty_A xi nearest
  a x Aa Ux (ltW close_quarter).
have [rs [xs _]] := @whitney_overlap_geometry R m A closed_A nonempty_A xi nearest S cover
  a x s Aa Ux (ltW close_quarter) active.
have ratio := @whitney_overlap_radius R m A closed_A S cover x s Ux active.
have Us := @whitney_center_in_domain R m A S cover s active.1.
have ds0 := @whitney_nearest_positive R m A xi nearest s Us.
have dsx : dist s <= 3*dist x by lra.
have small_s : dist s < Num.min (scales p) (scales 0%N) by lra.
have [sp s0] : dist s < scales p /\ dist s < scales 0%N.
  by move: small_s; rewrite lt_min=> /andP[].
have triangle := @whitney_three_point_inequality R m x (xi s) s.
have same : N (x-s) = N (s-x) by rewrite -opprB inner_normN.
split.
- exact: eventually p _ (andb_true_intro (conj ds0 sp)).
- exact: small _ (andb_true_intro (conj ds0 s0)).
- by rewrite ds0 dsx.
- by rewrite same in triangle; lra.
Qed.

End InfiniteExtensionOverlap.
