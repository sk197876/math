(** MK2, Lemma 7.6. Subtract the affine comparison map
    and identify the actual differential of the error. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  InnerNorm HilbertFormCompactness RealNormUP NormRegularity NormRegularityOperations
  NormRegularityLinearMaps NormClassOneUP NormDifferentialUP NormDifferentialDirectional
  NormFiniteLinearBound NormDifferentialLinear NormDifferentialArithmetic FiniteCoordinates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AffineErrorClassical.
Variables (R : realType) (m : nat) (Y : lmodType R) (NY : Y -> R).
Hypothesis GY : is_real_norm NY.
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation GX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Variables (U : set X) (hU : forall x, U x -> norm_domain_interior NX U x).

Theorem mk2_7_6_smooth_affine_error (f : X -> Y) (F : X -> Hom X Y) (a : Y) (b : Hom X Y) :
  norm_class_all_orders GX GY U f -> is_norm_class_one_field NX NY U f F ->
  let v x := f x-(b x+a) in
  norm_class_all_orders GX GY U v /\
  is_norm_class_one_field NX NY U v (fun x => F x-b).
Proof.
move=> hSmooth hFirst v.
pose L := -b.
have hL := @norm_finite_linear_bounded R X Y NX NY GX GY m
  (@coordinate_basis R m) (@coordinate_basisP R m) L.
have eV : v=(fun x => (f x+L x)+(-a)).
  by apply: funext=> x; rewrite /L /v -(scaleN1r b) hom_scaleE scaleN1r opprD addrA.
have hClass j : norm_class GX GY U v j.
  rewrite eV.
  have hLinear := @norm_class_linear R X Y NX NY GX GY U L j hU hL.
  have hConst := @norm_class_constant R X Y NX NY GX GY U (-a) j hU.
  exact (norm_class_add (norm_class_add (hSmooth j) hLinear) hConst).
split; first exact hClass.
have [Dv hDv] := (@norm_class_firstP R X Y NX NY GX GY U v).1 (hClass 1%N).
have eDv x : U x -> Dv x=F x-b.
  move=> hx.
  have hD1 := @norm_differential_add R X Y NX NY GY U f L x (F x) L
    (norm_class_one_differential hFirst hx)
    (@norm_differential_linear R X Y NX NY GX GY U x L (hU hx) hL).
  have hC := @norm_differential_constant R X Y NX NY GX GY U x (-a) (hU hx).
  have hD2 := @norm_differential_add R X Y NX NY GY U (fun y => f y+L y)
    (fun _ => -a) x (F x+L) 0 hD1 hC.
  rewrite -eV addr0 in hD2.
  exact (norm_differential_unique GX GY (norm_class_one_differential hDv hx) hD2).
constructor; first exact (norm_class_one_zero hDv).
- by move=> x hx; rewrite -eDv //; exact: (norm_class_one_differential hDv hx).
move=> x hx eps he.
have [d [hd hB]] := norm_class_one_continuity hDv hx he.
by exists d; split=> // y hy hY u0; rewrite -!eDv //; exact: hB.
Qed.
End AffineErrorClassical.
