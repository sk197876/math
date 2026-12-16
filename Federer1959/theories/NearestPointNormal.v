(** Federer (1959), 4.8(2), pp. 434–436. The nearest-point
    displacement satisfies the normal inequality on each tangent
    direction, by the quadratic inequality for the secants. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities InnerConvex InnerNearestUP RealNormUP
  HilbertFormCompactness TangentConeUP TangentConeBasic NormalConeUP.
From Federer1959 Require Import NearestPointDisplacements.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NearestPointNormal.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation P := (@federer1959_unique_displacements R n).
Local Notation Q := (@federer1959_nearest_displacements R n).

(** The final direction Q ⊆ Nor in 4.8(2). The proof only uses
    the actual inequality for the nearest point, so A may be an
    arbitrary subset with that point. This covers local graph pieces. *)
Lemma federer1959_nearest_displacement_normal (A : set E) (a v : E) :
  Q A a v -> inner_normal_cone N B A a v.
Proof.
move=> hNear u hu.
have ha := inner_nearest_member_law hNear.
have hQuadratic b (hb : A b) : 2*B v (b-a) <= N (b-a)^+2.
  rewrite -federer1959_displacement_weak_halfspace.
  exact: (federer1959_nearest_displacementsP v ha).1 hNear b hb.
case: (leP (B v u) 0)=> // hPos.
pose c := N v + (N u + 1).
have hc : 0 < c.
  have hv := inner_norm_nonnegative hB v.
  have hu0 := inner_norm_nonnegative hB u.
  rewrite /c; lra.
pose e := Num.min 1 (B v u/(2*c)).
have he : 0 < e by rewrite /e lt_min ltr01 divr_gt0 // mulr_gt0 ?ltr0n.
have he1 : e <= 1 := real_minimum_left_bound _ _.
have hSmall : (2*c)*e <= B v u.
  rewrite mulrC -ler_pdivlMr; last by rewrite mulr_gt0 ?ltr0n.
  exact: real_minimum_right_bound _ _.
have [b [s [hb [hs [hbNear hApproach]]]]] := hu e he.
pose w := s*:(b-a).
have hSep : N (u-w) < e.
  by rewrite -opprB inner_normN; exact hApproach.
have hW : N w <= N u + 1.
  have h := inner_norm_triangle hB u (w-u).
  rewrite addrC subrK in h.
  apply: le_trans h _; rewrite lerD2l.
  exact: ltW (lt_le_trans hApproach he1).
have hQ := hQuadratic b hb.
have hWpair : 2*B v w <= N w * N (b-a).
  have hProd := ler_wpM2l (ltW hs) hQ.
  rewrite /w (bilZr (inner_bilinear hB)) (real_seminorm_scale hN.1) (ger0_norm (ltW hs)).
  change (2*(s*B v (b-a)) <= (s*N (b-a))*N (b-a)).
  by rewrite mulrCA -[s*N (b-a)*N (b-a)]mulrA -expr2.
have hWbound : 2*B v w <= (N u + 1)*e.
  apply: le_trans hWpair _.
  exact: ler_pM (inner_norm_nonnegative hB _) (inner_norm_nonnegative hB _) hW (ltW hbNear).
have hErr := inner_cauchy_upper hB v (u-w).
have hE : B v (u-w) <= N v*e :=
  le_trans hErr (ler_wpM2l (inner_norm_nonnegative hB _) (ltW hSep)).
have hSum : B v u = B v w + B v (u-w).
  by rewrite -(bilDr (inner_bilinear hB)) addrC subrK.
have hVbound : B v w <= (N u + 1)*e.
  case: (leP (B v w) 0)=> [hLe|hGt].
  - exact: le_trans hLe (mulr_ge0 (addr_ge0 (inner_norm_nonnegative hB u) ler01) (ltW he)).
  - apply: le_trans _ hWbound.
    by rewrite mulrC mulr_natr mulr2n lerDl ltW.
have hTotal : B v u <= c*e.
  rewrite hSum /c mulrDl [B v w+B v (u-w)]addrC.
  exact: lerD hE hVbound.
have hStrict : c*e < (2*c)*e.
  by rewrite (ltr_pM2r he) mulrC mulr_natr mulr2n ltrDl.
by move: (le_lt_trans hTotal (lt_le_trans hStrict hSmall)); rewrite ltxx.
Qed.

(** Source for [federer1959_4_8_2_nearest_displacements]: Theorem
    4.8(2), the convexity of both displacement sets and the two
    inclusions. The definitions and proof use the actual closest
    point and also apply when A is not closed. *)
Theorem federer1959_4_8_2_nearest_displacements (A : set E) (a : E) : A a ->
  [/\ is_inner_convex (P A a), is_inner_convex (Q A a), P A a `<=` Q A a &
    Q A a `<=` inner_normal_cone N B A a].
Proof.
move=> ha; split.
- exact: federer1959_unique_displacements_convex ha.
- exact: federer1959_nearest_displacements_convex ha.
- by move=> v [hNear _].
- exact: federer1959_nearest_displacement_normal.
Qed.

Lemma federer1959_nearest_point_normal (A : set E) (x a : E) :
  @is_inner_nearest R E B hB x A a -> inner_normal_cone N B A a (x-a).
Proof.
move=> hNear; apply: federer1959_nearest_displacement_normal.
by rewrite /federer1959_nearest_displacements addrC subrK.
Qed.
End NearestPointNormal.
