(** Federer (1969), 5.2.8(1), p. 544.  Dilation transports the
    tangent hyperplane of the unit sphere to each sphere of positive
    radius arising from the annular boundary in 4.1.31, p. 391. *)
From mathcomp Require Import all_boot all_order all_algebra reals classical_sets.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm HilbertFormCompactness UnitSphereSpace
  TangentConeUP TangentConeBasic SphericalOrthogonalTangents.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section SphereTangent.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation hip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hip).

(** Source for [ball_sphere_tangent_dilation]: 3.1.21, p. 233.
    Dilation of the base set by a positive scalar preserves its tangent
    directions.  The factor in the defining secant compensates for the
    dilation. *)
Lemma ball_sphere_tangent_dilation (S T : set X) (r : R) x v :
  0 < r -> (forall y, S y -> T (r *: y)) ->
  norm_tangent_cone N S x v -> norm_tangent_cone N T (r *: x) v.
Proof.
move=> hr hST hv eps he.
have hed : 0 < eps / r by rewrite divr_gt0.
have [y [a [hy [ha [hyx hyv]]]]] :=
  (@norm_tangent_two_radii R X N S x v).1 hv (eps/r) eps hed he.
exists (r *: y),(a/r); split; first exact: hST hy.
split; first by rewrite divr_gt0.
rewrite -scalerBr; split.
- rewrite inner_normZ (ger0_norm (ltW hr)) mulrC.
  by move: hyx; rewrite ltr_pdivlMr.
- by rewrite scalerA (divfK (lt0r_neq0 hr)).
Qed.

(** Source for [ball_sphere_unit_normal]: the outward unit normal
    in 5.2.8(1), p. 544, is the position vector divided by the radius. *)
Lemma ball_sphere_unit_normal (r : R) x :
  0 < r -> N x = r -> N (r^-1 *: x) = 1.
Proof.
move=> hr hx; have hir : 0 <= r^-1 by rewrite invr_ge0; exact: ltW hr.
rewrite inner_normZ (ger0_norm hir) hx.
by rewrite mulVf //; exact: lt0r_neq0 hr.
Qed.

(** Source for [ball_sphere_tangent_hyperplane]: 3.2.47, p. 283,
    applied by dilation to the normal in 5.2.8(1), p. 544. *)
Theorem ball_sphere_tangent_hyperplane (r : R) x :
  0 < r -> N x = r ->
  norm_tangent_cone N [set y | N y = r] x = [set v | ip v (r^-1 *: x) = 0].
Proof.
move=> hr hx; have hr0 := lt0r_neq0 hr.
have hir : 0 < r^-1 by rewrite invr_gt0.
pose u := r^-1 *: x.
have hu : N u = 1 := ball_sphere_unit_normal hr hx.
have hSphere := @euclidean_unit_sphere_tangent_hyperplane R n u hu.
have hxu : r *: u = x by rewrite /u scalerA (divff hr0) scale1r.
apply/seteqP; split=> v hv.
- have ht : norm_tangent_cone N (@euclidean_unit_sphere_set R n) u v.
    apply: (ball_sphere_tangent_dilation hir _ hv) => y hy.
    exact: ball_sphere_unit_normal hr hy.
  rewrite hSphere in ht; exact: eq_trans (inner_symmetric hip v u) ht.
- have ht : norm_tangent_cone N (@euclidean_unit_sphere_set R n) u v.
    rewrite hSphere; change (ip u v = 0).
    exact (eq_trans (inner_symmetric hip u v) hv).
  rewrite -hxu; apply: (ball_sphere_tangent_dilation hr _ ht) => y hy.
  change (N y = 1) in hy; change (N (r *: y) = r).
  by rewrite inner_normZ (ger0_norm (ltW hr)) hy mulr1.
Qed.
End SphereTangent.
