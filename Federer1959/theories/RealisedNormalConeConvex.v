(** Federer (1959), supporting 4.8(12), p. 440.
    Convex combinations of realised displacements are realised
    by 4.8(2). Continue their rays to the radius r. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerConvex InnerNearestUP InnerNormalization
  HilbertFormCompactness RealNormUP.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements.
From Federer1959 Require Import NearestRayContinuation RealisedNormalCone.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RealisedNormalConeConvex.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation reach := (@federer1959_reach_at R n).
Local Notation C := (@federer1959_realised_normal_cone R n).

Lemma federer1959_realised_normal_positive_length (v : E) :
  v!=0 -> 0<N v.
Proof. by move=> hv; rewrite lt_neqAle inner_norm_nonnegative andbT eq_sym inner_norm_eq0. Qed.

Lemma federer1959_realised_normal_add (A : set E) (a : E) (r : R) (u v : E) :
  closed A -> A a -> 0<r -> (r%:E<reach A a)%E ->
  C A a r u -> C A a r v -> C A a r (u+v).
Proof.
move=> hc ha hr hR hu hv.
case: (eqVneq u 0) hu=> [->|hu0] hu; first by rewrite add0r.
case: (eqVneq v 0) hv=> [->|hv0] hv; first by rewrite addr0.
case: (eqVneq (u+v) 0)=> [->|hS0]; first exact: federer1959_realised_normal_zero.
have huN := federer1959_realised_normal_positive_length hu0.
have hvN := federer1959_realised_normal_positive_length hv0.
have hSN := federer1959_realised_normal_positive_length hS0.
pose d := N u+N v.
have hd : 0<d := addr_gt0 huN hvN.
pose b := N v/d.
have hb : 0<=b by rewrite /b divr_ge0 ?ltW.
have hb1 : b<=1 by rewrite /b ler_pdivrMr // mul1r /d; lra.
pose p := (r/N u)*:u.
pose q := (r/N v)*:v.
have hp : federer1959_unique_displacements A a p :=
  (federer1959_realised_normal_direction ha hr hR hu0).1 hu.
have hq : federer1959_unique_displacements A a q :=
  (federer1959_realised_normal_direction ha hr hR hv0).1 hv.
have hBlend := federer1959_unique_displacements_convex ha hp hq hb hb1.
pose w := (r/d)*:(u+v).
have hCoeffP : (1-b)*(r/N u)=r/d.
  by rewrite /b /d; field; rewrite ?gt_eqF ?addr_gt0.
have hCoeffQ : b*(r/N v)=r/d by rewrite /b; field; rewrite ?gt_eqF.
have hE : (1-b)*:p+b*:q=w.
  by rewrite /p /q !scalerA hCoeffP hCoeffQ /w scalerDr.
rewrite hE in hBlend.
pose e := inner_normalize hP (u+v).
have hUnit : N e = 1 := inner_normalize_norm hP hS0.
pose s := (r/d)*N (u+v).
have hs : 0<s by rewrite /s mulr_gt0 ?divr_gt0.
have he : s*:e=w.
  by rewrite /s -scalerA /e (inner_normalizeK hP hS0).
have hStart : federer1959_unique_nearest A (a+s*:e) a by rewrite he.
have hEnd := @federer1959_nearest_ray_to_reach R n A a e s r hc hUnit hs hStart (ltW hr) hR.
apply/(federer1959_realised_normal_direction ha hr hR hS0).
by rewrite /e /inner_normalize scalerA in hEnd.
Qed.

Lemma federer1959_realised_normal_convex (A : set E) (a : E) (r : R) :
  closed A -> A a -> 0<r -> (r%:E<reach A a)%E -> is_inner_convex (C A a r).
Proof.
move=> hc ha hr hR u v hu hv t h0 h1.
have hOne : 0<=1-t by rewrite subr_ge0.
exact (@federer1959_realised_normal_add A a r ((1-t)*:u) (t*:v) hc ha hr hR
  (@federer1959_realised_normal_scale R n A a r u (1-t) hu hOne)
  (@federer1959_realised_normal_scale R n A a r v t hv h0)).
Qed.
End RealisedNormalConeConvex.
