(** Allard and Almgren (1976), 3(1), pp. 88–89, in Euclidean
    space. A vector field vanishing on the line through the
    boundary points has positive tangential divergence away
    from the line. This is the Euclidean part of the estimate
    for Y = F + D sigma^2 E_a in the printed proof. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities HilbertFormCompactness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section TwoBoundaryPointsCoercivity.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Variables (Q : Hom E E) (D r : R) (a : E).

Definition allard_almgren_3_1_radial_field (x : E) :=
  Q (x-a) + (D * N (Q (x-a))^+2) *: (x-a).

Theorem allard_almgren_3_1_euclidean_coercivity (x e : E) :
  0 <= D -> 0 <= r -> 4*D*r^+2 <= 1/4 ->
  N (x-a) <= r -> N e = 1 -> P (Q e) e = N (Q e)^+2 ->
  1/2*N (Q e)^+2 + D/4*N (Q (x-a))^+2 <=
    P (Q e + (2*D*P (Q (x-a)) (Q e)) *: (x-a) +
      (D*N (Q (x-a))^+2) *: e) e.
Proof.
move=> D0 r0 small inside unit projected.
have unit_pair : P e e = 1 by rewrite -(@inner_norm_sqr R E P hP e) unit expr1n.
rewrite !(bilDl (inner_bilinear hP)) !(bilZl (inner_bilinear hP)) projected unit_pair ?mulr1.
pose b := N (Q e).
pose d := N (Q (x-a)).
have b0 : 0 <= b := inner_norm_nonnegative hP _.
have d0 : 0 <= d := inner_norm_nonnegative hP _.
have ip_projection : `|P (Q (x-a)) (Q e)| <= d*b := inner_cauchy hP _ _.
have ip_radial : `|P (x-a) e| <= r.
  apply: le_trans (inner_cauchy hP _ _) _.
  by rewrite unit mulr1.
have cross : `|2*D*P (Q (x-a)) (Q e)*P (x-a) e| <= 2*D*d*b*r.
  rewrite !normrM (ger0_norm D0) (ger0_norm (ler0n R 2)).
  have coefficient0 : 0 <= 2*D by rewrite mulr_ge0 ?ler0n.
  have size := ler_wpM2l coefficient0 ip_projection.
  rewrite mulrA in size.
  exact: (ler_pM (mulr_ge0 coefficient0 (normr_ge0 _)) (normr_ge0 _) size ip_radial).
have square0 : 0 <= (b/2-2*D*d*r)^+2 := sqr_ge0 _.
have square_bound : 4*D^+2*d^+2*r^+2 <= D/4*d^+2.
  have compare := ler_wpM2r (mulr_ge0 D0 (sqr_ge0 d)) small.
  nra.
have young : 2*D*d*b*r <= b^+2/4 + D/4*d^+2 by nra.
have neg := ler_norm (- (2*D*P (Q (x-a)) (Q e)*P (x-a) e)).
rewrite normrN in neg.
have lower_cross : -(b^+2/4+D/4*d^+2) <= 2*D*P (Q (x-a)) (Q e)*P (x-a) e.
  have upper_opposite := le_trans neg (le_trans cross young).
  lra.
have positive_term : 0 <= D*d^+2 := mulr_ge0 D0 (sqr_ge0 d).
have b2_nonnegative : 0 <= b^+2 := sqr_ge0 b.
fold b d.
change (1/2*b^+2 + D/4*d^+2 <=
  b^+2 + 2*D*P (Q (x-a)) (Q e)*P (x-a) e + (D*d^+2)*1).
rewrite mulr1.
nra.
Qed.

End TwoBoundaryPointsCoercivity.
