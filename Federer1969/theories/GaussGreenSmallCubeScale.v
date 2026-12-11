(** Federer (1969), 4.1.31, p. 391:
    the affine rescaling places the
    printed unit cube inside the
    original controlled neighbourhood. The earlier
    coordinate cube norm bound supplies
    the dimension-dependent radius. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra.
From Federer Require Import RealNormUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCubeRadius
  GaussGreenHalfBoxUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [gauss_green_small_cube_scale]: the
    actual positive affine scale fitting
    W inside any original norm
    neighbourhood, supporting the use of
    3.1.23 in 4.1.31, p. 391.
    No compactness or boundedness premise
    is imposed on the original A. *)
Theorem gauss_green_small_cube_scale (R : realType) n (d : R) :
  0<d -> exists s : R,0<s /\ forall y,@gauss_green_unit_cube R n y ->
    inner_norm (@euclidean_inner_productP R n) (s*:y)<d.
Proof.
move=> hd.
pose D : R := Num.sqrt n%:R.
have hD : 0<=D := sqrtr_ge0 _.
pose C : R := 2*(D+1).
have hC : 0<C by rewrite /C; nra.
pose s : R := d/C.
have hs : 0<s by rewrite /s divr_gt0.
have hIdentity : s*C=d by rewrite /s divfK ?gt_eqF.
have hSmall : s*D<d by rewrite /C in hIdentity; nra.
exists s; split; first exact hs.
move=> y hy.
have hNorm := @euclidean_coordinate_cube_norm_bound R n y 1 (@ler01 R)
  (fun i=>ltW (hy i)).
rewrite mulr1 in hNorm.
rewrite inner_normZ (ger0_norm (ltW hs)).
apply: le_lt_trans _ hSmall.
apply: ler_wpM2l; first exact: ltW hs.
exact: hNorm.
Qed.
