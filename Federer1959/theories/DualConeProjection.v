(** Federer (1959), supporting 4.8(12) and the convex-cone clause
    of 4.16, pp. 440 and 448. Project onto a nonempty closed
    convex cone and use the orthogonal residual as the projection
    onto its dual cone. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerMetric InnerNearestUP InnerConvex InnerProductLaws BilinearNegation
  NearestConvexVariational WhitneyNearestCenters.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DualConeProjection.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation D := (@federer1959_distance R n).

Definition federer1959_dual_cone (C : set E) : set E :=
  fun v=>forall u, C u -> P v u<=0.
Local Notation dual := federer1959_dual_cone.

Lemma federer1959_nearest_cone_residual (C : set E) (x p : E) :
  C 0 -> is_inner_convex C -> (forall v t, C v -> 0<=t -> C (t*:v)) ->
  is_inner_nearest hP x C p ->
  dual C (x-p) /\ P (x-p) p=0.
Proof.
move=> h0 hC hScale hp.
have hpC := inner_nearest_member_law hp.
have hVar z (hz : C z) := @inner_nearest_convex_variational R _ P hP C hC x p hp z hz.
have hLo := hVar 0 h0.
rewrite sub0r (bilNr (inner_bilinear hP)) in hLo.
have hHi := hVar (2*:p) (hScale p 2 hpC (ler0n R 2)).
have he : 2*:p-p=p.
  by change ((1+1)*:p-p=p); rewrite scalerDl !scale1r addrK.
rewrite he in hHi.
have hOrt : P (x-p) p=0 by lra.
split=> // z hz.
by move: (hVar z hz); rewrite (bilBr (inner_bilinear hP)) hOrt subr0.
Qed.

Lemma federer1959_dual_cone_bipolar (C : set E) :
  closed C -> C 0 -> is_inner_convex C -> (forall v t, C v -> 0<=t -> C (t*:v)) ->
  dual (dual C)=C.
Proof.
move=> hC h0 hv hScale.
have hNE : C !=set0 by exists (0:E).
apply/seteqP; split=> x hx.
- have [p hp] := @whitney_nearest_point_exists R n C hC hNE x.
  have [hDual hOrt] := federer1959_nearest_cone_residual h0 hv hScale hp.
  have hB := hx _ hDual.
  rewrite (inner_symmetric hP x (x-p)) in hB.
  have he : x=(x-p)+p by rewrite subrK.
  have hB0 : P (x-p) (x-p)<=0.
    by move: hB; rewrite {2}he (bilDr (inner_bilinear hP)) hOrt addr0.
  have hP0 : P (x-p) (x-p)=0 by have hN := inner_nonnegative hP (x-p); lra.
  have hxp : x=p.
    apply/eqP.
    by rewrite -subr_eq0 -(inner_self_eq0 hP) hP0.
  rewrite hxp; exact: inner_nearest_member_law hp.
- move=> y hy.
  by rewrite (inner_symmetric hP x y); exact: hy x hx.
Qed.

Theorem federer1959_4_16_dual_cone_distance (C : set E) (x : E) :
  closed C -> C 0 -> is_inner_convex C -> (forall v t, C v -> 0<=t -> C (t*:v)) ->
  (D C x * D C x + D (dual C) x * D (dual C) x)%E = ((N x)^+2)%:E.
Proof.
move=> hC h0 hCv hScale.
have hNE : C !=set0 by exists (0:E).
have [p hp] := @whitney_nearest_point_exists R n C hC hNE x.
pose q := x-p.
have [hQ hOrt] := federer1959_nearest_cone_residual h0 hCv hScale hp.
have hpC := inner_nearest_member_law hp.
have hEq : x=q+p by rewrite /q subrK.
have hNear : is_inner_nearest hP x (dual C) q.
  rewrite hEq.
  apply/(federer1959_nearest_displacementsP p hQ)=> v hv.
  rewrite federer1959_displacement_weak_halfspace (bilBr (inner_bilinear hP)).
  have hVP : P p v<=0 by rewrite (inner_symmetric hP p v); exact: hv p hpC.
  have hQP : P p q=0 by rewrite (inner_symmetric hP p q); exact: hOrt.
  have hN0 := sqr_ge0 (N (v-q)).
  lra.
have hD1 := (@federer1959_distance_nearest R n C x p hpC).2 hp.
have hD2 := (@federer1959_distance_nearest R n (dual C) x q hQ).2 hNear.
have hPQ : x-q=p by rewrite hEq [q+p]addrC addrK.
have hSq : (N x)^+2=(N q)^+2+(N p)^+2.
  rewrite {1}hEq !inner_norm_sqr
    (bilDl (inner_bilinear hP) q p (q+p))
    (bilDr (inner_bilinear hP) q q p) (bilDr (inner_bilinear hP) p q p).
  by rewrite (inner_symmetric hP p q) hOrt addr0 add0r.
rewrite hD1 hD2 -/q hPQ -!EFinM -EFinD hSq !expr2.
by [].
Qed.
End DualConeProjection.
