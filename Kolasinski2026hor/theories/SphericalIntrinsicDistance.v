(** MK2, Example 3.8. The intrinsic distance of two unit points
    is their shorter great-circle angle. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric UnitSphereSpace ExtendedRealOrderTopology CircularTrigonometrySealed.
From Carmo1992 Require Import SphereAngles SphereDistance.
From MK2 Require Import PositiveCosineZero IntrinsicDistance.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.

(** Source for [mk2_3_8_spherical_intrinsic_distance]: MK2 3.8,
    the semicircle bound and cosine formula for the original
    intrinsic metric. The finite value is the central angle of
    do Carmo, Chapter 3, 2.11 and Chapter 7, 2.8. *)
Theorem mk2_3_8_spherical_intrinsic_distance (R : realType) n
    (x y : inner_metric_space (@euclidean_inner_productP R n)) :
  (2 <= n)%N -> @euclidean_unit_sphere_set R n x -> @euclidean_unit_sphere_set R n y ->
  let rho := mk2_intrinsic_distance (@euclidean_unit_sphere_set R n) x y in
  rho = (fine rho)%:E /\ (0 <= fine rho)%R /\ (fine rho <= @mk2_pi R)%R /\
  @CircularTrigonometry.cosine R (fine rho) = @euclidean_inner_product R n x y.
Proof.
move=> hn hx hy; rewrite /= mk2_intrinsic_distance_federer.
rewrite (@carmo_spherical_distance R n x y hn hx hy) /= mk2_piE.
have [h0 [hPi hCos]] := carmo_sphere_angle_cosine hx hy.
by repeat split.
Qed.
