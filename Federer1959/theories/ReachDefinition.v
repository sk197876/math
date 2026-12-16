(** Federer (1959), Definition 4.1, p. 432. The distance is the
    infimum of the pointwise distances. The reach at a point
    is the supremum of radii on which the nearest point is
    unique. The reach of the set is the infimum of these values. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric InnerNearestUP.
From Federer1959 Require Import NearestPointDisplacements.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section ReachDefinition.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation EM := (inner_metric_space hP).

Definition federer1959_distance (A : set E) (x : E) : \bar R :=
  ereal_inf [set (N (x-a))%:E | a in A].

Definition federer1959_reach_at (A : set E) (a : EM) : \bar R :=
  ereal_sup [set r%:E | r in [set r : R | ball a r `<=` federer1959_unp A]].

Definition federer1959_reach (A : set E) : \bar R :=
  ereal_inf [set federer1959_reach_at A a | a in A].

Lemma federer1959_distance_upper (A : set E) (x a : E) :
  A a -> federer1959_distance A x <= (N (x-a))%:E.
Proof. move=> ha; apply: ereal_inf_lbound; by exists a. Qed.

Lemma federer1959_distance_nearest (A : set E) (x a : E) : A a ->
  (federer1959_distance A x=(N (x-a))%:E <-> is_inner_nearest hP x A a).
Proof.
move=> ha; split.
- move=> hd; constructor=> // b hb.
  by move: (federer1959_distance_upper x hb); rewrite hd lee_fin.
- move=> hNear; apply/eqP; rewrite eq_le; apply/andP; split.
  + exact: (@federer1959_distance_upper A x a ha).
  + apply: le_ereal_inf_tmp=> _ [b hb <-].
    by rewrite lee_fin; exact: (@inner_nearest_minimal_law R E _ hP x A a hNear b hb).
Qed.

(** The radius lower bound used in the last paragraph of MK2
    Corollary 3.17, directly from the infimum and supremum. *)
Lemma federer1959_reach_lower (A : set E) (rho : R) :
  (forall x, federer1959_distance A x<rho%:E -> federer1959_unp A x) ->
  rho%:E <= federer1959_reach A.
Proof.
move=> hUnique; apply: le_ereal_inf_tmp=> _ [a ha <-].
apply: ereal_sup_ubound; exists rho=> //.
move=> x hx; apply: hUnique.
have hd : (N (x-a))%:E<rho%:E.
  rewrite lte_fin.
  have he : (mdist (x:EM) a < rho)%R.
    rewrite metric_sym; by move: hx; rewrite ballEmdist.
  exact he.
exact: le_lt_trans (federer1959_distance_upper x ha) hd.
Qed.

(** A point at distance strictly below the reach has a unique
    nearest point. A point of A at smaller distance places it
    in a ball covered by the local supremum. *)
Lemma federer1959_reach_unique (A : set E) (x : E) :
  federer1959_distance A x < federer1959_reach A -> federer1959_unp A x.
Proof.
move=> h.
have [_ [a ha <-] hA] := ereal_inf_lt h.
have hLocal : federer1959_reach A <= federer1959_reach_at A a.
  apply: ereal_inf_lbound; by exists a.
have [_ [r hr <-] hR] := ereal_sup_gt (lt_le_trans hA hLocal).
apply: hr.
rewrite ballEmdist; change (is_true ((mdist (a:EM) x < r)%R)).
rewrite metric_sym; by move: hR; rewrite lte_fin.
Qed.
End ReachDefinition.
