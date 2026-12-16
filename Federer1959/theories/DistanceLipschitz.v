(** Federer (1959), 4.8(1), pp. 434 and 436. For a nonempty
    closed set the distance is a real one-Lipschitz function. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP InnerNearestUP
  EuclideanClosedDistanceNearest WhitneyNearestCenters.
From Federer1959 Require Import ReachDefinition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DistanceLipschitz.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation E := (inner_metric_space hP).
Local Notation N := (inner_norm hP).

Lemma federer1959_4_8_1_distance_finite (A : set E) :
  closed A -> A !=set0 -> forall x : E,
  federer1959_distance A x \is a fin_num.
Proof.
move=> hC hA x.
have [a ha] := @whitney_nearest_point_exists R n A hC hA x.
have hEq := (@federer1959_distance_nearest R n A x a (inner_nearest_member_law ha)).2 ha.
by rewrite hEq fin_numE.
Qed.

Lemma federer1959_4_8_1_distance_lipschitz (A : set E) :
  closed A -> A !=set0 -> forall x y : E,
  `|fine (federer1959_distance A x)-fine (federer1959_distance A y)|<=N (x-y).
Proof.
move=> hC hA x y.
have hOne (p q : E) : fine (federer1959_distance A p)<=fine (federer1959_distance A q)+N (p-q).
  have [a ha] := @whitney_nearest_point_exists R n A hC hA q.
  have hb := @federer1959_distance_upper R n A p a (inner_nearest_member_law ha).
  have hFin := @federer1959_4_8_1_distance_finite A hC hA p.
  rewrite -(fineK hFin) lee_fin in hb.
  apply: le_trans hb _.
  have hqa := (@federer1959_distance_nearest R n A q a (inner_nearest_member_law ha)).2 ha.
  rewrite hqa /= [(N (q-a)+N (p-q))]addrC.
  have he : p-a=(p-q)+(q-a) by rewrite addrA subrK.
  by rewrite {1}he; exact: inner_norm_triangle.
rewrite ler_norml; apply/andP; split.
- rewrite lerNl opprB lerBlDr.
  rewrite (real_seminorm_subtract (inner_norm_real_norm hP).1 x y).
  by rewrite addrC; exact (hOne y x).
- by rewrite lerBlDr addrC; exact (hOne x y).
Qed.
End DistanceLipschitz.
