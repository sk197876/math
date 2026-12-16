(** MK2, Remark 4.9. The second differential of the nearest-point
    map controls its centred second differences along tangent lines.
    Use the four-point remainder of Federer (1969), 3.1.11. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities RealNormUP HilbertFormCompactness
  EuclideanHomOperator FiniteCoordinates NormClassOneUP NormClassOneNormalization NormDifferentialUP NormDifferentialLocal
  NormFiniteLinearBound NormSecondDifferenceUP NormSecondDifferenceEstimate HomSpaceTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightReachSecondDifference.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).

Lemma mk2_height_reach_second_difference_remainder (A : set X) (f : X -> X) (D : X -> H)
    (a : X) (B : Hom X H) :
  is_norm_class_one_field N N A f D ->
  has_norm_differential N ON A D a B ->
  has_norm_quadratic_second_remainder N N f a B.
Proof.
move=> hf hD e he.
have hHalf : 0<e/2 by rewrite divr_gt0 ?ltr0n.
have [r [hr hDom]] := norm_differential_interior hD.
have [d [hd hRem]] := norm_differential_remainder hD hHalf.
pose rho := Num.min r d/3.
have hMin : 0<Num.min r d by rewrite lt_min hr hd.
have hPos : 0<rho by rewrite /rho divr_gt0 ?ltr0n.
have hR : 2*rho<r.
  have hB : Num.min r d<=r by rewrite ge_min lexx.
  rewrite /rho; lra.
have hSmall : 2*rho<d.
  have hB : Num.min r d<=d by rewrite ge_min lexx orbT.
  rewrite /rho; lra.
pose D0 x := D (a+x).
pose F x := f (a+x)-f a.
pose A0 := [set x | A (a+x)].
have hDf x (hx : N x<2*rho) :
    has_norm_differential N N A0 F x (D0 x).
  exact: (norm_differential_translate (f a)
    (norm_class_one_differential hf (hDom x (lt_trans hx hR)))).
have hD00 : D0 0=D a by rewrite /D0 addr0.
have hDr x (hx : N x<2*rho) w : N ((D0 x-D0 0-B x) w)<=(e/2)*N x*N w.
  rewrite hD00.
  have hR0 := hRem x (hDom x (lt_trans hx hR)) (lt_trans hx hSmall).
  have hB := hom_operator_norm_bound hP hP (@coordinate_basisP R n)
    (D (a+x)-D a-B x) w.
  exact: le_trans hB (ler_wpM2r (inner_norm_nonnegative hP w) hR0).
have hB v : norm_bounded_linear N N (B v).
  exact: (@norm_finite_linear_bounded R X X N N NX NX
    n (@coordinate_basis R n) (@coordinate_basisP R n) (B v)).
exists rho; split=> // u v hu hv.
have hFour := @norm_second_difference_estimate R X X N N NX NX A0 F D0 B
  (e/2) rho (ltW hHalf) hPos hDf hDr hB u v hu hv.
rewrite /F norm_second_difference_translate in hFour.
have hDouble : 2*(e/2)=e by lra.
by rewrite hDouble in hFour.
Qed.
End HeightReachSecondDifference.
