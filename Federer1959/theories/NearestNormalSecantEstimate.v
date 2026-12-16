(** Federer (1959), supporting 4.8(11), p. 439. Expand the
    squared distance to the base point at the extended endpoint. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric RealNormUP HilbertFormCompactness.
From Federer1959 Require Import ReachDefinition DistanceLipschitz.
From Federer1959 Require Import NearestDistanceGradient TangentConeDistanceLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NearestNormalSecantEstimate.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation D := (@federer1959_distance R n).

Lemma federer1959_normal_displacement_secant_bound (A : set E) (a u w : E) (r t : R) :
  closed A -> A a -> 0<r -> 0<t -> N w=r ->
  fine (D A (a+t*:u+w))=fine (D A (a+t*:u))+r ->
  2*r*fine (D A (a+t*:u)) <= t^+2*N u^+2+2*t*P u w.
Proof.
move=> hc ha hr ht hw hD.
pose d := fine (D A (a+t*:u)).
have h0 : 0<=d := federer1959_distance_fine_nonnegative A _.
have hUp := federer1959_fine_distance_upper (a+t*:u+w) hc ha.
rewrite hD -/d in hUp.
have he : a+t*:u+w-a=t*:u+w by rewrite -[a+t*:u+w]addrA [a+(t*:u+w)]addrC addrK.
rewrite he in hUp.
have hSq : (d+r)^+2<=N (t*:u+w)^+2.
  exact: (lerXn2r 2%N (addr_ge0 h0 (ltW hr)) (inner_norm_nonnegative hP _) hUp).
have hN : N (t*:u+w)^+2=t^+2*N u^+2+2*t*P u w+r^+2.
  have hExpand (v : X) : N (v+w)^+2=N v^+2+2*P v w+N w^+2.
    rewrite !inner_norm_sqr (bilDl (inner_bilinear hP)) !(bilDr (inner_bilinear hP)).
    rewrite (inner_symmetric hP w v); lra.
  rewrite hExpand (real_seminorm_scale NX.1) (ger0_norm (ltW ht)) (bilZl (inner_bilinear hP)) exprMn hw.
  change (t^+2*N u^+2+2*(t*P u w)+r^+2=t^+2*N u^+2+2*t*P u w+r^+2).
  ring.
rewrite hN in hSq.
have hd2 := sqr_ge0 d.
change (2*r*d<=t^+2*N u^+2+2*t*P u w).
rewrite !expr2 in hSq hd2 *.
nra.
Qed.
End NearestNormalSecantEstimate.
