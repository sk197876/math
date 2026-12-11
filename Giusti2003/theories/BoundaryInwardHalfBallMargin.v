(** Giusti (2003), section 3.3, pp. 88–89. Translating by twice
    the smoothing radius in the inward normal direction leaves
    room for the translated convolution kernel. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  FiniteCoordinates EuclideanCoordinateMetric SphereIntegralParametric EllipticSymbolOperator.
From GT2001 Require Import LocalMollification.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryInwardHalfBallMargin.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation e := (@coordinate_basis R m ord0).
Local Notation upper r := [set x : X | NX x < r /\ 0 < x ord0].
Local Notation closed_upper r := [set x : X | NX x <= r /\ 0 <= x ord0].

Theorem giusti_3_6_inward_half_ball_margin (r R0 h : R) x :
  0 < h -> r+4*h < R0 -> closed_upper r x ->
  @gt_7_3_interior_domain R m (upper R0) h ((2*h)*:e+x).
Proof.
move=> hh hr [hx hx0].
pose y := (2*h)*:e+x.
exists (3*h/2); split; first by lra.
move=> z hz.
have he : NX e = 1 := @coordinate_basis_inner_norm R m ord0.
have hScale : NX ((2*h)*:e) = 2*h.
  by rewrite inner_normZ he mulr1 ger0_norm ?mulr_ge0 ?ler0n ?ltW.
have hY := @inner_norm_triangle R X _ hX ((2*h)*:e) x.
have hZ := @inner_norm_triangle R X _ hX (z-y) y.
have eY : (z-y)+y=z by rewrite subrK.
have h32 : 3*h/2 < 2*h.
  rewrite ltr_pdivrMr ?ltr0n // -subr_gt0.
  have -> : 2*h*2-3*h=h by ring.
  exact: hh.
split.
- rewrite eY in hZ; rewrite hScale in hY.
  change (is_true (NX y <= 2*h+NX x)) in hY.
  have hTop : 3*h/2+(2*h+NX x) < 2*h+(2*h+r).
    apply: le_lt_trans (lerD (lexx (3*h/2)) (lerD (lexx (2*h)) hx)) _.
    by rewrite ltrD2r.
  have eTop : 2*h+(2*h+r)=r+4*h by ring.
  rewrite eTop in hTop.
  exact: (le_lt_trans hZ (le_lt_trans (lerD hz hY) (lt_trans hTop hr))).
have hCoord : `|(z-y) ord0| <= NX (z-y) := @euclidean_coordinate_norm_bound R m ord0 (z-y).
have hY0 : y ord0 = 2*h+x ord0.
  by rewrite /y /coordinate_basis !ffunE ?eqxx ?scalar_scaleE mulr1.
have hZ0 : -((z-y) ord0) <= NX (z-y).
  by apply: le_trans (ler_norm (-((z-y) ord0))) _; rewrite normrN.
have eN : (z-y) ord0=z ord0-y ord0 by rewrite !ffunE.
have hN := le_lt_trans hZ0 (le_lt_trans hz h32).
rewrite eN opprB hY0 in hN.
have eL : 2*h+x ord0-z ord0 = 2*h+(x ord0-z ord0) by ring.
rewrite eL -{2}[2*h]addr0 ltrD2l subr_lt0 in hN.
exact: le_lt_trans hx0 hN.
Qed.
End BoundaryInwardHalfBallMargin.
