(** MK2, Remark 5.2. An orthogonal change of coordinates transports
    distances and uniqueness of nearest points, hence the reach bound. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal ereal.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNearestUP.
From Federer1959 Require Import NearestPointDisplacements ReachDefinition.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section RegraphReachTransport.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R k).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R k).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).

Lemma mk2_orthogonal_image_reach_lower (A : set X) (L : Hom X Y) (r : R) :
  (forall z, exists x, L x = z) -> (forall x, NY (L x) = N x) ->
  r%:E<=federer1959_reach A -> r%:E<=federer1959_reach (L @` A).
Proof.
move=> hSurj hNorm hReach.
have hDist x y : NY (L x-L y) = N (x-y) by rewrite -(linB (hom_linear L)) hNorm.
have hDistance x : federer1959_distance (L @` A) (L x) = federer1959_distance A x.
  rewrite /federer1959_distance.
  congr ereal_inf; apply/seteqP; split=> t.
  - move=> [z [a ha <-] <-]; exists a=> //; by rewrite hDist.
  - move=> [a ha <-]; exists (L a); first by exists a.
    by rewrite hDist.
have hNearest x a (ha : A a) :
    is_inner_nearest hB (L x) (L @` A) (L a) <-> is_inner_nearest hP x A a.
  have hL : (L @` A) (L a) by exists a.
  rewrite -(federer1959_distance_nearest (L x) hL)
    -(federer1959_distance_nearest x ha) hDistance hDist.
  by [].
apply: federer1959_reach_lower=> y.
have [x <-] := hSurj y.
rewrite hDistance=> hNear.
have [a [ha hUnique]] := federer1959_reach_unique (lt_le_trans hNear hReach).
exists (L a); split.
- exact: (hNearest x a (inner_nearest_member_law ha)).2 ha.
- move=> b hb.
  have [c hc he] := inner_nearest_member_law hb.
  subst b.
  by rewrite (hUnique c ((hNearest x c hc).1 hb)).
Qed.
End RegraphReachTransport.
