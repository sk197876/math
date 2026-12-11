(** Federer (1969), 4.1.31, p. 391:
    existence of the original global
    first-coordinate cube normal form. Reuse
    the actual 3.1.23 straightening, actual
    tangent plane and earlier finite
    linear coordinates; no normalized chart
    is added as a caller
    hypothesis. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanSubmanifoldUP
  GaussGreenFirstNormalChartUP GaussGreenFirstNormalChartExistence
  GaussGreenControlledStraightening GaussGreenBoundaryStraighteningUP
  GaussGreenBoundaryStraighteningFromControlled.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Source for [gauss_green_boundary_straightening_exists]:
    the complete original coordinate reduction
    before the half-box computation in
    4.1.31, p. 391. It uses
    only a class-one hypersurface and
    the chosen original point. *)
Theorem gauss_green_boundary_straightening_exists
    (R : realType) j (B : set (R_n R (j+1)%N)) b :
  @is_euclidean_submanifold R (j+1)%N j 1%N B -> B b ->
  exists F g,@is_gauss_green_boundary_straightening R j B b F g.
Proof.
move=> hB hb.
have [r [F [g [hr hControlled]]]] := @gauss_green_controlled_straightening_exists
  R (j+1)%N j B b hB hb.
have [beta [gamma hChart]] := @gauss_green_first_normal_chart_exists R j B b hB hb.
exact: (@gauss_green_boundary_straightening_from_controlled R j B b r F g
  beta gamma hb hr hControlled hChart).
Qed.
