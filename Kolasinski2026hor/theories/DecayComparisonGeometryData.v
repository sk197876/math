(** Kolasiński, Lemma 9.13. Retain the graph agreement, reach
    and nearest-point localisation used again in Lemma 10.7. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From Allard Require Import AllardGrassmann.
From MK2 Require Import HeightCylinderGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayComparisonGeometryData.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).

Definition mk2_9_13_comparison_geometry (T : projection_grassmann R n m)
    (p : Hom (E n) (E m)) (s : R) (u cut : X m -> X l) (M : set (X n)) : Prop :=
  (forall x, N m x <= 3*s/2 -> cut x=u x) /\
  ((16*s)%:E <= @federer1959_reach R n M)%E /\
  forall z, @mk2_closed_cylinder R n m T (0:X n) s s z ->
    [ /\ federer1959_unp M z,
      (federer1959_distance M z <= (17*s/16)%:E)%E &
      N m (p (federer1959_nearest_point M z)) < 3*s/2 ].

End DecayComparisonGeometryData.
