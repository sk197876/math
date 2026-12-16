(** Menne (2010), 3.14 and the proof of 3.15(6)(7), pp. 389, 397–399.
    The adjoints give the horizontal and transverse coordinate sections
    used to express the distance and tangent of each graph sheet. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerProductUP InnerProductLaws Bilinear Hom OrthogonalMaps CoveringFamilyUP.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import ApproximationStatement.
From Menne2012 Require Import ProjectionPairGeometry Approximation315Height.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CoordinateSections.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation IF := (@euclidean_inner_productP R n).
Local Notation IG := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (inner_metric_space IF).
Local Notation Z := (inner_metric_space IG).
Local Notation E := (R_n R (n+m)).
Local Notation F := (R_n R n).
Local Notation G := (R_n R m).
Local Notation GP := (projection_grassmann R (n+m) n).
Variables (T : GP) (p : Hom E F) (q : Hom E G).

(** The coordinate inverse is an orthogonal sum of its two sections. *)
Theorem menne_3_14_coordinate_sections :
  menne_3_14_projections T p q ->
  exists (j : Hom F E) (k : Hom G E),
    (forall y, p (j y) = y) /\ (forall z, p (k z) = 0) /\
    (forall y, q (j y) = 0) /\ (forall z, q (k z) = z) /\
    (forall y, inner_norm IP (j y) = inner_norm IF y) /\
    (forall z, inner_norm IP (k z) = inner_norm IG z) /\
    forall x : X, j (p x)+k (q x) = x.
Proof.
move=> projections.
have [j [k [[j_orth j_adj] [k_orth k_adj] T_range pk]]] := projections.
have pj y : p (j y) = y.
  apply/eqP; rewrite -subr_eq0; apply/eqP.
  apply: (inner_left_separates IF)=> u.
  rewrite (bilBl (inner_bilinear IF)) euclidean_inner_symmetric.
  by rewrite (j_adj u (j y)) (j_orth u y) euclidean_inner_symmetric subrr.
have qj y : q (j y) = 0.
  have [_ zero] := menne_projection_T_parts projections (j y).
  have fixed : (set_val T : Hom E E) (j y) = j y by apply/T_range; exists y.
  by rewrite fixed in zero.
have qk z : q (k z) = z.
  apply/eqP; rewrite -subr_eq0; apply/eqP.
  apply: (inner_left_separates IG)=> u.
  rewrite (bilBl (inner_bilinear IG)) euclidean_inner_symmetric.
  by rewrite (k_adj u (k z)) (k_orth u z) euclidean_inner_symmetric subrr.
have norm_j y : inner_norm IP (j y) = inner_norm IF y := orthogonal_map_norm IF IP j_orth y.
have norm_k z : inner_norm IP (k z) = inner_norm IG z := orthogonal_map_norm IG IP k_orth z.
exists j, k; repeat first [assumption | split].
move=> x; symmetry.
exact: (@menne_projection_pair_decomposition R n m p q j k j_orth j_adj k_orth k_adj pk x).
Qed.

End CoordinateSections.
