(** Federer (1969), 4.1.28, p. 385:
    finitely many oriented cubes can be placed in
    disjoint parts of the same R^m. This supporting
    translation step requires m>0 and never adds a
    coordinate to the original parameter space. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals topology ring.
From Federer Require Import RealNormUP NormMetric NormOpenDomainLaws
  NormClassOneUP NormCompactFunctionBound InnerNorm HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanCoordinateMetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [norm_compact_source_radius]: the compact
    source sets in 4.1.28(3), p. 385, have
    finite norm bounds. Reuse 3.1.13, p. 224;
    the empty compact set needs no selected point. *)
Lemma norm_compact_source_radius (R : realType) (X : lmodType R)
    (NX : X -> R) (hNX : is_real_norm NX) (C : set X) :
  @compact (real_norm_metric_space hNX) C ->
  exists r : R, 0<r /\ forall x, C x -> NX x<=r.
Proof.
move=> hCompact.
have hIdentity : norm_class_zero NX NX setT (fun x : X => x).
  move=> a _; split; first exact: norm_full_domain_interior.
  move=> epsilon hEpsilon; exists epsilon; split; first exact: hEpsilon.
  move=> h _ hSmall.
  have hCancel : (a+h)-a=h by rewrite addrAC subrr add0r.
  by rewrite hCancel.
exact: (@norm_class_zero_compact_bounded R X X NX NX hNX hNX
  setT C (fun x : X => x) hCompact (fun _ _ => Logic.I) hIdentity).
Qed.

(** Source for [positive_euclidean_compacts_separated_translate]:
    separate two compact sources by translation along one
    original coordinate, supporting the finite cube source
    in 4.1.28(3), p. 385. The dimension is
    unchanged, and either compact may be empty. *)
Theorem positive_euclidean_compacts_separated_translate
    (R : realType) m (hM : (0<m)%N)
    (C D : set (R_n R m)) :
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m))) C ->
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m))) D ->
  exists z : R_n R m, forall x, C x -> forall y, D y -> x<>z+y.
Proof.
move=> hC hD.
pose NX := inner_norm (@euclidean_inner_productP R m).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R m).
have [r [hR hCapC]] := @norm_compact_source_radius R (R_n R m) NX hNX C hC.
have [s [hS hCapD]] := @norm_compact_source_radius R (R_n R m) NX hNX D hD.
pose i0 : 'I_m := Ordinal hM.
pose e := @coordinate_basis R m i0.
pose z := (r+s+1)*:e.
exists z=> x hx y hy hEqual.
have hCoordinate := congr1 (fun v : R_n R m => v i0) hEqual.
rewrite /z /e /coordinate_basis !ffunE in hCoordinate.
change (x i0 = (r+s+1)*(if i0 == i0 then 1 else 0)+ y i0) in hCoordinate.
rewrite eqxx mulr1 in hCoordinate.
have hX := le_trans (@euclidean_coordinate_norm_bound R m i0 x) (@hCapC x hx).
have hY := le_trans (@euclidean_coordinate_norm_bound R m i0 y) (@hCapD y hy).
move: hX; rewrite ler_norml=> /andP [hXLow hXHigh].
move: hY; rewrite ler_norml=> /andP [hYLow hYHigh].
have hLower := lerD (lexx (r+s+1)) hYLow.
have hCancel : (r+s+1)-s=r+1 by ring.
rewrite hCancel -hCoordinate in hLower.
have hStrict : r+0<r+1 by rewrite ltrD2l; exact: ltr01.
rewrite addr0 in hStrict.
have hImpossible := lt_le_trans hStrict (le_trans hLower hXHigh).
by move: hImpossible; rewrite ltxx.
Qed.

(** Source for [positive_euclidean_compact_translate_disjoint]:
    the disjoint compact-image form of the preceding
    translation, for the existing compact Lipschitz gluing
    theorem used in 4.1.28, p. 385. *)
Theorem positive_euclidean_compact_translate_disjoint
    (R : realType) m (hM : (0<m)%N)
    (C D : set (R_n R m)) :
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m))) C ->
  @compact (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R m))) D ->
  exists z : R_n R m, forall x, C x -> ~((fun y => z+y) @` D) x.
Proof.
move=> hC hD.
have [z hSeparate] := @positive_euclidean_compacts_separated_translate R m hM C D hC hD.
exists z=> x hx [y hy hImage].
exact: (@hSeparate x hx y hy (esym hImage)).
Qed.
