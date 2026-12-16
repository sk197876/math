(** Federer (1959), 4.1 and 4.8(2), pp. 432–436. The sets P and
    Q contain the displacements from a point a for which a is,
    respectively, the unique nearest point and a nearest point. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric InnerConvex InnerNearestUP
  MetricSetDistanceUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NearestPointDisplacements.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation M := (inner_metric_space hB).
Local Notation nearest := (@is_inner_nearest R E B hB).

(** The graph and domain of the nearest-point map in 4.1. *)
Definition federer1959_unique_nearest (A : set E) (x a : E) :=
  nearest x A a /\ forall b, nearest x A b -> b=a.

Definition federer1959_unp (A : set E) : set E :=
  fun x => exists a, federer1959_unique_nearest A x a.

Definition federer1959_unique_displacements (A : set E) (a : E) : set E :=
  fun v => federer1959_unique_nearest A (a+v) a.

Definition federer1959_nearest_displacements (A : set E) (a : E) : set E :=
  fun v => nearest (a+v) A a.

Lemma federer1959_distance_attained (A : set M) (d : M -> R) (x a : M) :
  is_metric_set_distance A d -> A a ->
  (d x=N (x-a) <-> nearest x A a).
Proof.
move=> hd ha; split.
- move=> he; constructor=> // b hb.
  rewrite -he; exact: (@metric_set_distance_lower R [the metricType R of M] A d hd x b hb).
- move=> hNear; apply/eqP; rewrite eq_le; apply/andP; split.
  + exact: (@metric_set_distance_lower R [the metricType R of M] A d hd x a ha).
  + exact: (@metric_set_distance_greatest R [the metricType R of M] A d hd x
      (N (x-a)) (fun b hb => inner_nearest_minimal_law hNear hb)).
Qed.

(** The two comparisons in the proof of 4.8(2). *)
Lemma federer1959_nearest_displacementsP (A : set E) (a v : E) : A a ->
  (federer1959_nearest_displacements A a v <-> forall b, A b -> N v <= N (a+v-b)).
Proof.
move=> ha.
have hav : a+v-a=v by rewrite [a+v]addrC addrK.
split.
- move=> h b hb.
  by move: (inner_nearest_minimal_law h hb); rewrite hav.
- move=> h; constructor=> // b hb.
  by rewrite hav; exact: h b hb.
Qed.

Lemma federer1959_unique_displacementsP (A : set E) (a v : E) : A a ->
  (federer1959_unique_displacements A a v <-> forall b, A b -> b != a -> N v < N (a+v-b)).
Proof.
move=> ha.
have hav : a+v-a=v by rewrite [a+v]addrC addrK.
split.
- move=> [hNear hUnique] b hb hba.
  have hLe := (federer1959_nearest_displacementsP v ha).1 hNear b hb.
  rewrite lt_neqAle hLe andbT.
  apply/eqP=> he.
  have hNearB : nearest (a+v) A b.
    constructor=> // z hz; rewrite -he.
    exact: (federer1959_nearest_displacementsP v ha).1 hNear z hz.
  by rewrite (hUnique b hNearB) eqxx in hba.
- move=> h; split.
  + apply/(federer1959_nearest_displacementsP v ha)=> b hb.
    case: (eqVneq b a)=> [->|hne]; first by rewrite hav.
    exact: ltW (h b hb hne).
  + move=> b hNearB.
    case: (eqVneq b a)=> // hne.
    have hLe := inner_nearest_minimal_law hNearB ha.
    rewrite hav in hLe.
    by move: (lt_le_trans (h b (inner_nearest_member_law hNearB) hne) hLe); rewrite ltxx.
Qed.

(** The squared-norm calculation in the proof of 4.8(2),
    written in coordinates centred at the actual point a. *)
Lemma federer1959_displacement_square (a b v : E) :
  N (a+v-b)^+2 - N v^+2 = N (b-a)^+2 - 2*B v (b-a).
Proof.
have -> : a+v-b = v-(b-a) by rewrite opprB addrA [v+a]addrC.
rewrite !inner_norm_sqr (bilBl (inner_bilinear hB)) !(bilBr (inner_bilinear hB)).
rewrite (inner_symmetric hB (b-a) v) (bilBr (inner_bilinear hB)); lra.
Qed.

Lemma federer1959_displacement_convex_gap (a b v w : E) (t : R) :
  2*B ((1-t)*:v+t*:w) (b-a) = (1-t)*(2*B v (b-a))+t*(2*B w (b-a)).
Proof.
rewrite (bilDl (inner_bilinear hB)) !(bilZl (inner_bilinear hB)).
change (2*((1-t)*B v (b-a)+t*B w (b-a)) = (1-t)*(2*B v (b-a))+t*(2*B w (b-a)) :> R).
ring.
Qed.

Lemma federer1959_displacement_weak_halfspace (a b v : E) :
  (N v <= N (a+v-b)) = (2*B v (b-a) <= N (b-a)^+2).
Proof.
rewrite -(@ler_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative //.
apply/idP/idP.
- move=> h; have hs := federer1959_displacement_square a b v; lra.
- move=> h; have hs := federer1959_displacement_square a b v; lra.
Qed.

Lemma federer1959_displacement_strict_halfspace (a b v : E) :
  (N v < N (a+v-b)) = (2*B v (b-a) < N (b-a)^+2).
Proof.
rewrite -(@ltr_pXn2r _ 2) ?nnegrE ?inner_norm_nonnegative //.
apply/idP/idP.
- move=> h; have hs := federer1959_displacement_square a b v; lra.
- move=> h; have hs := federer1959_displacement_square a b v; lra.
Qed.

Lemma federer1959_nearest_displacements_convex (A : set E) (a : E) : A a ->
  is_inner_convex (federer1959_nearest_displacements A a).
Proof.
move=> ha v w hV hW t ht0 ht1.
apply/(federer1959_nearest_displacementsP _ ha)=> b hb.
rewrite federer1959_displacement_weak_halfspace federer1959_displacement_convex_gap.
have hVb := (federer1959_nearest_displacementsP v ha).1 hV b hb.
have hWb := (federer1959_nearest_displacementsP w ha).1 hW b hb.
rewrite federer1959_displacement_weak_halfspace in hVb.
rewrite federer1959_displacement_weak_halfspace in hWb.
have hT : 0 <= 1-t by rewrite subr_ge0.
have h := lerD (ler_wpM2l hT hVb) (ler_wpM2l ht0 hWb).
by rewrite -mulrDl subrK mul1r in h.
Qed.

Lemma federer1959_unique_displacements_convex (A : set E) (a : E) : A a ->
  is_inner_convex (federer1959_unique_displacements A a).
Proof.
move=> ha v w hV hW t ht0 ht1.
case: (eqVneq t 0)=> [->|htNe0]; first by rewrite subr0 scale1r scale0r addr0.
case: (eqVneq t 1)=> [->|htNe1]; first by rewrite subrr scale0r scale1r add0r.
apply/(federer1959_unique_displacementsP _ ha)=> b hb hba.
rewrite federer1959_displacement_strict_halfspace federer1959_displacement_convex_gap.
have hVb := (federer1959_unique_displacementsP v ha).1 hV b hb hba.
have hWb := (federer1959_unique_displacementsP w ha).1 hW b hb hba.
rewrite federer1959_displacement_strict_halfspace in hVb.
rewrite federer1959_displacement_strict_halfspace in hWb.
have ht : 0 < t by rewrite lt_neqAle eq_sym htNe0 ht0.
have htL : t < 1 by rewrite lt_neqAle htNe1 ht1.
have hT : 0 < 1-t by rewrite subr_gt0.
have hVt : (1-t)*(2*B v (b-a)) < (1-t)*N (b-a)^+2 by rewrite (ltr_pM2l hT).
have hWt : t*(2*B w (b-a)) < t*N (b-a)^+2 by rewrite (ltr_pM2l ht).
have h := ltrD hVt hWt.
by rewrite -mulrDl subrK mul1r in h.
Qed.
End NearestPointDisplacements.
