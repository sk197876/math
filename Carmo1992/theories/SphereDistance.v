(** do Carmo, Chapter 3, 2.11 and Chapter 7, 2.8, for the unit
    Euclidean sphere. A shorter great-circle arc realises the
    distance, whose value is the central angle. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric UnitSphereSpace ExtendedRealOrderTopology RiemannianDistance.
From Carmo1992 Require Import SphereAngles SphereDistanceArcUpper SphereDistanceLower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [carmo_spherical_distance]: the shortest great-circle
    length that follows from the geodesic description in Chapter 3,
    2.11 and the minimizing-geodesic conclusion of Chapter 7, 2.8.
    The shorter arc gives the upper bound. The lower bound follows
    by summing the angular comparisons on a fine curve partition. *)
Theorem carmo_spherical_distance (R : realType) n
    (x y : inner_metric_space (@euclidean_inner_productP R n)) :
  (2 <= n)%N -> @euclidean_unit_sphere_set R n x -> @euclidean_unit_sphere_set R n y ->
  riemannian_distance (@euclidean_unit_sphere_set R n)
    (fun _ => @euclidean_inner_product R n) x y = (carmo_sphere_angle x y)%:E.
Proof.
move=> hn hx hy; apply/eqP; rewrite eq_le; apply/andP; split.
- exact: carmo_spherical_distance_upper hn hx hy.
- exact: carmo_spherical_distance_lower.
Qed.
