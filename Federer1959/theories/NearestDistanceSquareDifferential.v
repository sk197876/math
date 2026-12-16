(** Federer (1959), 4.8(5), pp. 434 and 437.
    At an interior point of the uniqueness domain, compare the squared
    distance with the squared distances to the two nearest points. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP RealNormUP InnerNorm InnerNormInequalities HilbertFormCompactness InnerMetric InnerNearestUP NormDifferentialUP.
From Federer1959 Require Import NearestPointDisplacements ReachDefinition NearestPointContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DistanceSquareDifferential.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation E := (inner_metric_space hP).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation unp := (@federer1959_unp R n).

Definition federer1959_distance_gradient_covector (v : X) : Hom X R^o.
Proof.
refine (@HomMap R X R^o (P v) _).
apply/asboolP; exact: (inner_bilinear hP).2.
Defined.

Lemma federer1959_distance_gradient_covectorE (v u : X) :
  federer1959_distance_gradient_covector v u = P v u.
Proof. by []. Qed.

Theorem federer1959_4_8_5_distance_square_differential (A : set E) (x : E) :
  closed A -> A !=set0 -> norm_domain_interior N (unp A) x ->
  has_norm_differential N (fun t : R^o=>`|t|) (unp A)
    (fun z=>fine (federer1959_distance A z)^+2) x
    (2*:federer1959_distance_gradient_covector (x-npp A x)).
Proof.
move=> hC hA hInt.
have hX : unp A x.
  have [r [hr hB]] := hInt.
  by move: (hB 0); rewrite inner_norm0 addr0; apply.
pose a := npp A x.
have near z (hz : unp A z) := (federer1959_nearest_point_specification hz).1.
have dE z (hz : unp A z) : fine (federer1959_distance A z)=N (z-npp A z).
  by rewrite ((federer1959_distance_nearest z (inner_nearest_member_law (near z hz))).2 (near z hz)).
have square (u w : X) : N (u+w)^+2 = N u^+2+2*P u w+N w^+2.
  rewrite !inner_norm_sqr (bilDl (inner_bilinear hP)) !(bilDr (inner_bilinear hP)).
  rewrite (inner_symmetric hP w u); lra.
constructor=> //.
- exists (2*N (x-a)); split; first exact: mulr_ge0 (ler0n R 2) (inner_norm_nonnegative hP _).
  move=> u.
  rewrite hom_scaleE federer1959_distance_gradient_covectorE.
  change (`|2*P (x-a) u| <= 2*N (x-a)*N u).
  by rewrite normrM (ger0_norm (ler0n R 2)) -mulrA; apply: ler_wpM2l; [exact: ler0n|exact: inner_cauchy].
move=> eps he.
have hQuarter : 0<eps/4 by rewrite divr_gt0 ?ltr0n.
have [r [hr hClose]] := @federer1959_4_8_4_nearest_point_continuous_at R n A x hC hA hX (eps/4) hQuarter.
exists (Num.min r (eps/2)); split; first by rewrite lt_min hr divr_gt0 ?ltr0n.
move=> u hy; rewrite lt_min=> /andP [hur hue].
pose y := x+u.
pose b := npp A y.
have heq : y-x=u by rewrite /y [x+u]addrC addrK.
have hxy : mdist x y<r.
  by change (N (x-y)<r); rewrite (real_seminorm_subtract (inner_norm_real_norm hP).1) heq.
have hNear : N (a-b)<eps/4 := hClose y hy hxy.
have hUp0 := inner_nearest_minimal_law (near y hy) (inner_nearest_member_law (near x hX)).
have hLo0 := inner_nearest_minimal_law (near x hX) (inner_nearest_member_law (near y hy)).
have hUp := lerXn2r 2%N (inner_norm_nonnegative hP _) (inner_norm_nonnegative hP _) hUp0.
have hLo := lerXn2r 2%N (inner_norm_nonnegative hP _) (inner_norm_nonnegative hP _) hLo0.
have ha : y-a = (x-a)+u by rewrite /y addrAC.
have hb : y-b = (x-b)+u by rewrite /y addrAC.
have hc : P (x-b) u = P (x-a) u+P (a-b) u.
  have <- : (x-a)+(a-b)=x-b by rewrite addrA subrK.
  by rewrite (bilDl (inner_bilinear hP)).
rewrite ha (square (x-a) u) in hUp.
have hDown : N (x-a)^+2+2*P (x-a) u+2*P (a-b) u+N u^+2<=N (y-b)^+2.
  rewrite hb (square (x-b) u) hc.
  change (is_true (N (x-a)^+2<=N (x-b)^+2)) in hLo.
  lra.
have hNorm := inner_norm_nonnegative hP u.
have hPair := inner_cauchy hP (a-b) u.
have hPairLo : -((eps/4)*N u) <= P (a-b) u.
  have hB := le_trans hPair (ler_wpM2r hNorm (ltW hNear)).
  by move: hB; rewrite ler_norml=> /andP [hB _].
change (`|fine (federer1959_distance A y)^+2 -
  fine (federer1959_distance A x)^+2 - (2*:federer1959_distance_gradient_covector (x-a)) u|
  <= eps*N u).
rewrite (dE y hy) (dE x hX) hom_scaleE federer1959_distance_gradient_covectorE.
have hUpper : N (y-b)^+2<=N (x-a)^+2+2*P (x-a) u+N u^+2 := hUp.
have hSquared := ler_wpM2r hNorm (ltW hue).
have hHalf : eps/2<=eps by lra.
have hProd := ler_wpM2r hNorm hHalf.
have hPairTwo := ler_wpM2l (ler0n R 2) hPairLo.
have hQuarterTwo : 2*(eps/4)=eps/2 by field; rewrite ?pnatr_eq0.
rewrite mulrN mulrA hQuarterTwo in hPairTwo.
have hProd0 := mulr_ge0 (ltW he) hNorm.
have hU2 := sqr_ge0 (N u).
change (`|N (y-b)^+2-N (x-a)^+2-2*P (x-a) u|<=eps*N u).
rewrite ler_norml; apply/andP; split; rewrite ?expr2 in hUpper hDown hU2 *; lra.
Qed.
End DistanceSquareDifferential.
