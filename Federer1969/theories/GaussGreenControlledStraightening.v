(** Federer (1969), 4.1.31, p. 391:
    apply the actual global supported
    straightening of 3.1.23, pp. 236–237,
    before the affine first-coordinate cube
    change. The original half-scale parameter
    gives a positive controlled neighbourhood,
    with both inverse maps and
    all original tangent-membership laws. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals lra.
From Federer Require Import RealNormUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanSubmanifoldUP
  SupportedStraighteningUP SubmanifoldSupportedStraightening.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [gauss_green_controlled_straightening_exists]:
    the actual 3.1.23 coordinate change
    invoked in the original Gauss–Green
    proof, 4.1.31, p. 391.
    The chosen radius is derived
    from the original positive threshold. *)
Theorem gauss_green_controlled_straightening_exists
    (R : realType) n j (B : set (R_n R n)) b :
  @is_euclidean_submanifold R n j 1%N B -> B b ->
  exists r F g,0<r /\
    is_controlled_tangent_straightening
      (inner_norm_real_norm (@euclidean_inner_productP R n)) B b (1/2) r F g 1%N.
Proof.
move=> hB hb.
have hHalf : 0 < (1/2:R) < 1 by apply/andP; split; lra.
have [rho [hRho hChoice]] := @federer_3_1_23 R n j 1%N B b (1/2)
  (leqnn 1%N) hB hb hHalf.
have hRadius : 0<rho/2 by lra.
have hSmall : rho/2<rho by lra.
have [F [g hF]] := hChoice (rho/2) hRadius hSmall.
exists (rho/2),F,g; by split.
Qed.
