(** Menne (2010), concluding assertion of Lemma 3.15(6), pp. 390 and 398.
    Apply (4) at the base point selected by the essential-supremum
    argument. The positive-density point on the resulting fibre is an
    atom of the multiple-valued approximation by (2). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm Hom MetricClosedBalls CoveringFamilyUP MeasureSupport MetricSetDistanceUP
  MetricDensities PartialFunctionUP PartialFunctionBasic EuclideanLebesgueDimensions
  EuclideanBallVolume MeasureUP MeasureRestriction MeasureEssentialNorm ExtendedRealBounds RealPower.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement
  Approximation315PlaneSupport.
From Menne2012 Require Import Lemma57Statement Lemma57Geometry ProjectionPairGeometry
  Approximation315Function Approximation315HeightNear Approximation315HeightSupremum.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PlaneSupremum.
Variables (R : realType) (n m Q : nat).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation E := (R_n R (n.+1+m)).
Local Notation X := (inner_metric_space (IP (n.+1+m))).
Local Notation Z := (inner_metric_space (IP m)).
Local Notation Y0 := (inner_metric_space (IP n.+1)).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation omega := (euclidean_unit_ball_volume R n.+1).
Local Notation N := (inner_norm (IP (n.+1+m))).
Variables (T : projection_grassmann R (n.+1+m) n.+1)
  (pi : Hom E (R_n R n.+1)) (sigma : Hom E (R_n R m)).
Hypothesis projections : menne_3_14_projections T pi sigma.
Local Notation Tm := (set_val T : Hom E E).
Variables (mu : set X -> \bar R) (A H : set X) (a : X)
  (r lambda L : R) (h : \bar R).
Local Notation C := (menne_cylinder T a r h).
Local Notation Y := (menne_3_15_Y mu pi A Q a r).
Local Notation f := (menne_3_15_f mu pi sigma A Q).
Local Notation base := (metric_closed_ball (pi a : Y0) r).
Local Notation deficit := (Leb (base `\` Y)).
Variables (S : menne_multiple_point_space Z Q) (dist : X -> R).
Local Notation g := (fun y : Y0 => menne_matching_distance (f y) S).

Theorem menne_3_15_6_plane_supremum :
  0 < r -> 0 < lambda <= 1 -> L <= 1 -> H `<=` C ->
  measure_measurable Leb Y ->
  (deficit <= ((1/2)*omega*(lambda/6*r)^+n.+1)%:E)%E ->
  is_metric_set_distance (measure_support (menne_qvalued_plane sigma S)) dist ->
  (forall x, H x -> forall y, Y y -> metric_closed_ball (pi x : Y0) (lambda*r) y ->
    exists2 z, A z /\ pi z = y &
      (exists k : nat, (0 < k)%N /\ partial_function_graph (metric_density n.+1 mu) z (k%:R)%:E) /\
      N ((z-x)-Tm (z-x)) <= L*N (Tm (z-x))) ->
  (extended_real_sup [set (dist x)%:E | x in H] <=
    measure_essential_norm (measure_restrict Leb Y) (fun t : R => (`|t|)%R) (partial_function_total g) +
    (2*real_power (fine deficit/omega) (n.+1%:R)^-1)%:E)%E.
Proof.
move=> r0 lambda_range L1 contained meas_Y small distance point.
apply: (@menne_3_15_height_supremum_of_near_estimate R X n pi H Y (pi a) r lambda dist g
  r0 lambda_range meas_Y small).
- move=> x Hx; change (mdist (pi a : Y0) (pi x) <= r).
  rewrite (@menne_projection_distanceE R n.+1 m pi sigma a x).1.
  exact: ((menne_cylinder_projections projections a x r h).1 (contained _ Hx)).1.
- move=> x y Hx Yy near.
  have [z [Az pz] [[k [k0 density_z]] transverse]] := point x Hx y Yy near.
  have fibre_z : menne2012_fibre pi A y z := conj Az pz.
  have [_ integer_z] := menne_3_15_Y_theta Yy fibre_z.
  have same := partial_function_single_valued integer_z density_z.
  have density0 : (0 < menne_3_15_theta mu z)%N.
    by case: same=> /eqP; rewrite eqr_nat => /eqP ->.
  have atom : menne_qpoint_support (f y) (sigma z : Z).
    by rewrite /menne_qpoint_support /= (menne_3_15_f_at projections Yy fibre_z).
  have bound := @menne_3_15_height_near R n.+1 m Q T pi sigma projections (f y) S
    dist distance x z L atom transverse.
  apply: le_trans bound _.
  rewrite pz lerD2r.
  by move: (ler_wpM2r (mdist_ge0 (pi x : Y0) y) L1); rewrite mul1r.
Qed.

End PlaneSupremum.
