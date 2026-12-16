(** Federer (1959), Definition 4.1, p. 432.
    A surjective linear isometry preserves distance, unique
    nearest points and the radii in the definition of reach. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNearestUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ReachIsometry.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation X := (inner_metric_space hP).
Variable F : Hom E E.
Hypothesis norm_F : forall z, N (F z) = N z.
Hypothesis onto_F : forall z, exists y, F y = z.

Local Lemma reach_isometry_injective : injective F.
Proof.
move=> x y equal.
apply/eqP; rewrite -subr_eq0 -(inner_norm_eq0 hP) -norm_F.
by rewrite (linB (hom_linear F)) equal subrr inner_norm0.
Qed.

Lemma federer1959_nearest_isometry (A : set E) (x a : E) :
  is_inner_nearest hP (F x) (F @` A) (F a) <-> is_inner_nearest hP x A a.
Proof.
split.
- move=> near.
  have [y Ay equal] := inner_nearest_member_law near.
  have same : a = y by apply: reach_isometry_injective; exact: esym equal.
  split; first by rewrite same.
  move=> z Az.
  have in_image : (F @` A) (F z) by exists z.
  have near_z := inner_nearest_minimal_law near in_image.
  by rewrite -!(linB (hom_linear F)) !norm_F in near_z.
- move=> near; split.
  + exists a; first exact: inner_nearest_member_law near.
    exact: erefl.
  + move=> _ [y Ay <-].
    change (N (F x-F a) <= N (F x-F y)).
    rewrite -!(linB (hom_linear F)) !norm_F.
    exact (@inner_nearest_minimal_law R E _ hP x A a near y Ay).
Qed.

Lemma federer1959_unp_isometry (A : set E) x :
  federer1959_unp (F @` A) (F x) <-> federer1959_unp A x.
Proof.
split.
- move=> [a [near unique]]; have [y Fy] := onto_F a.
  have near_y : is_inner_nearest hP (F x) (F @` A) (F y) by rewrite Fy.
  exists y; split; first exact: (federer1959_nearest_isometry A x y).1 near_y.
  move=> z near_z; apply: reach_isometry_injective.
  rewrite Fy.
  exact: unique _ ((federer1959_nearest_isometry A x z).2 near_z).
- move=> [a [near unique]]; exists (F a); split.
  + exact: (federer1959_nearest_isometry A x a).2 near.
  + move=> z near_z; have [y Fy] := onto_F z.
    have near_y : is_inner_nearest hP (F x) (F @` A) (F y) by rewrite Fy.
    by rewrite -Fy (unique _ ((federer1959_nearest_isometry A x y).1 near_y)).
Qed.

Lemma federer1959_reach_at_isometry (A : set E) a :
  federer1959_reach_at (F @` A) (F a) = federer1959_reach_at A a.
Proof.
have distance x y : mdist (F x:X) (F y:X) = mdist (x:X) (y:X).
  by rewrite !inner_metric_distanceE -(linB (hom_linear F)) norm_F.
have in_ball (r : R) x : ball (F a:X) r (F x:X) <-> ball (a:X) r (x:X).
  rewrite !ballEmdist.
  change (is_true (mdist (F a:X) (F x:X) < r) <-> is_true (mdist (a:X) (x:X) < r)).
  by rewrite distance.
rewrite /federer1959_reach_at; congr ereal_sup.
apply/seteqP; split=> _ [r included <-]; exists r=> //.
- move=> x close; apply/(federer1959_unp_isometry A x); apply: included.
  exact: (in_ball r x).2 close.
- move=> z close; have [x Fx] := onto_F z.
  rewrite -Fx.
  apply/(federer1959_unp_isometry A x); apply: included.
  by apply: (in_ball r x).1; rewrite Fx.
Qed.

Theorem federer1959_reach_isometry (A : set E) :
  federer1959_reach (F @` A) = federer1959_reach A.
Proof.
rewrite /federer1959_reach; congr ereal_inf.
apply/seteqP; split=> c.
- move=> [_ [a Aa <-] value]; exists a; first exact Aa.
  by rewrite -value federer1959_reach_at_isometry.
- move=> [a Aa value]; exists (F a); first by exists a.
  by rewrite federer1959_reach_at_isometry.
Qed.

End ReachIsometry.
