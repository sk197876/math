(** MK2, Corollary 3.17. Symmetry of the actual graph
    Hessian, in the Euclidean operator norm convention. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP EuclideanHomOperator HomOperatorNorm HomSpaceTopology FiniteCoordinates
  NormDifferentialUP NormDifferentialLocal NormDifferentialLinear NormDifferentialSubtraction NormClassOneNormalization NormSecondDifferenceUP
  NormSecondDifferenceEstimate NormSecondDifferenceSymmetry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphHessianSymmetry.
Variables (R : realType) (m q : nat).
Local Notation V := (R_n R m).
Local Notation W := (R_n R q).
Local Notation H := (Hom V W).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation hW := (@euclidean_inner_productP R q).
Local Notation NV := (inner_norm hV).
Local Notation NW := (inner_norm hW).
Local Notation GV := (inner_norm_real_norm hV).
Local Notation GW := (inner_norm_real_norm hW).
Local Notation NH := (@euclidean_operator_norm R m q).

Lemma mk2_graph_operator_hessian_symmetric (A : set V) (f : V->W)
    (D : V->H) x (K : Hom V H) :
  (forall z, A z -> has_norm_differential NV NW A f z (D z)) ->
  has_norm_differential NV NH A D x K -> forall u v, K v u=K u v.
Proof.
move=> hD hK.
apply: (@norm_quadratic_second_remainder_symmetric R V W NV NW GV GW f x K).
move=> e he.
have he2 : 0<e/2 by rewrite divr_gt0 // ltr0n.
have [rho [hR hDom]] := norm_differential_interior hK.
have [d [hd hRem]] := norm_differential_remainder hK he2.
pose r := Num.min rho d/3.
have hmin : 0<Num.min rho d by rewrite lt_min hR hd.
have hr : 0<r by rewrite /r divr_gt0 // ltr0n.
have hrr : 2*r<rho.
  have h := (ltac:(by rewrite ge_min lexx) : Num.min rho d<=rho).
  rewrite /r; lra.
have hrd : 2*r<d.
  have h := (ltac:(by rewrite ge_min lexx orbT) : Num.min rho d<=d).
  rewrite /r; lra.
pose F z := f (x+z)-f x.
pose E z := D (x+z).
pose A0 := [set z | A (x+z)].
have hF z (hz : NV z<2*r) : has_norm_differential NV NW A0 F z (E z).
  have hAz := hDom z (lt_trans hz hrr).
  exact: (@norm_differential_translate R V W NV NW A f x z (f x) (E z) (hD _ hAz)).
have hB (L : H) (w : V) := @hom_operator_norm_bound R V W _ _ hV hW m
  (@coordinate_basis R m) (@coordinate_basisP R m) L w.
have hE z (hz : NV z<2*r) w : NW ((E z-E 0-K z) w)<=(e/2)*NV z*NV w.
  have ha := hDom z (lt_trans hz hrr).
  have h := hRem z ha (lt_trans hz hrd).
  apply: le_trans (hB _ w) _.
  rewrite /E addr0.
  have hh := ler_wpM2r (inner_norm_nonnegative hV w) h.
  exact hh.
have hL v : norm_bounded_linear NV NW (K v).
  exists (NH (K v)); split.
  - exact (@hom_operator_norm_nonnegative R V W _ _ hV hW m
      (@coordinate_basis R m) (@coordinate_basisP R m) (K v)).
  - exact: hB.
exists r; split=> // u v hu hv.
have h := @norm_second_difference_estimate R V W NV NW GV GW A0 F E K (e/2) r
  (ltW he2) hr hF hE hL u v hu hv.
rewrite /F norm_second_difference_translate in h.
have hTwo : 2*(e/2)=e by lra.
by rewrite hTwo in h.
Qed.
End ReachGraphHessianSymmetry.
