(** Allard (1972), proof of 6.3, pp. 457–458, using
    2.8(5). An orthonormal frame identifies a disk in the
    projection plane with the Euclidean disk. Both the
    open and the closed disks have the stated volume. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom OrthogonalMaps Adjoint AdjointCriteria InnerProductLaws FiniteCoordinates EuclideanLinearJacobian
  InnerNormedTopology HausdorffMeasure HausdorffIsometricEmbedding EuclideanHausdorffLebesgue
  HausdorffClosedCoverAgreement
  MeasureUP MeasureBasic BorelRegularMeasureUP TopologicalBorel
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanClosedBallVolume
  MetricClosedBalls CoveringFamilyUP TangentIsometryPartialJacobian.
From Allard Require Import AllardGrassmann AllardRectifiableVarifolds AllardProjectionFormula
  AllardJacobians.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PlaneDiskVolume.
Variables (R : realType) (n k : nat).
Local Notation IP t := (@euclidean_inner_productP R t).
Local Notation E t := (R_n R t).
Local Notation X t := (inner_metric_space (IP t)).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom (E n) (E n)).
Local Notation F := [set x : X n | P x = x].
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation alpha := (euclidean_unit_ball_volume R k).

Lemma allard_plane_isometric_coordinates :
  exists (s : {linear E k -> E n}) (a : {linear E n -> E k}),
    [ /\ cancel s a,
      (forall x y : X k, mdist (s x : X n) (s y) = mdist x y),
      (forall x, P x = s (a x)), (forall y, P (s y) = s y) &
      forall q : R -> Prop,
        (s : X k -> X n) @` [set x | q (mdist (0 : X k) x)] =
        F `&` [set x | q (mdist (0 : X n) x)] ].
Proof.
have [u [s [_ _ orthogonal_s _ [factor_s fixed_s]]]] :=
  orthogonal_projector_frame_map (projection_grassmannP T).
pose a := inner_adjoint (IP k) (IP n) (@coordinate_basisP R k) s.
have inverse_s := (orthogonal_iff_adjoint_left_inverse (IP k)
  (inner_adjointP (IP k) (IP n) (@coordinate_basisP R k) s)).1 orthogonal_s.
have isometry (x y : X k) : mdist (s x : X n) (s y) = mdist x y.
  rewrite !inner_metric_distanceE -linearB.
  exact: (orthogonal_map_norm (IP k) (IP n) orthogonal_s).
have distance_zero (x : X k) : mdist (0 : X n) (s x) = mdist (0 : X k) x.
  by rewrite -[0 in LHS](linear0 s) isometry.
exists s, a; split=> // q.
apply/seteqP; split=> x.
- move=> [y hy <-]; split; first exact: fixed_s.
  by rewrite /= distance_zero.
- move=> [fix_x qx]; exists (a x); last by rewrite -factor_s.
  by rewrite /= -distance_zero -factor_s fix_x.
Qed.

Theorem allard_plane_disk_volume (r : R) : 0 < r ->
  H (F `&` metric_open_ball (0 : X n) r) = (alpha*r^+k)%:E /\
  H (F `&` metric_closed_ball (0 : X n) r) = (alpha*r^+k)%:E.
Proof.
move=> r0.
have [s [a [inverse_s isometry _ _ disk]]] := allard_plane_isometric_coordinates.
have invariance := @hausdorff_isometric_embedding_invariance R (X k) (X n) s a inverse_s isometry k.
have open_volume := @euclidean_ball_measure R k (0 : E k) r r0.
have closed_volume := @euclidean_closed_ball_normalized_volume R k (0 : X k) r (ltW r0).
split.
- rewrite /metric_open_ball -(@disk (fun t => t < r)) invariance.
  rewrite (euclidean_hausdorff_spherical_lebesgue _).1.
  have -> : [set x : X k | mdist (0 : X k) x < r] = [set x : X k | `|x-0| < r].
    apply/seteqP; split=> x.
    + change (mdist (0 : X k) x < r -> `|x-0| < r).
      by rewrite (@inner_metric_normE R (E k) _ (IP k)).
    + change (`|x-0| < r -> mdist (0 : X k) x < r).
      by rewrite (@inner_metric_normE R (E k) _ (IP k)).
  exact: open_volume.
- rewrite /metric_closed_ball -(@disk (fun t => t <= r)) invariance.
  by rewrite (euclidean_hausdorff_spherical_lebesgue _).1.
Qed.

Lemma allard_plane_disk_boundary_null r : 0 < r ->
  H (F `&` (metric_closed_ball (0 : X n) r `\` metric_open_ball (0 : X n) r)) = 0%E.
Proof.
move=> r0.
pose O := metric_open_ball (0 : X n) r.
pose C := metric_closed_ball (0 : X n) r.
have measure_H := @hausdorff_measure_is_measure R (X n) k.
have measurable_O := @borel_regular_borel_measurable R (X n) H measure_H
  (@hausdorff_measure_borel_regular R (X n) k) O (open_borel_set (metric_open_ball_open _ _)).
have O_C : O `<=` C by move=> x; exact: ltW.
have split_mass := measurable_O (F `&` C).
have inner : F `&` C `&` O = F `&` O by rewrite -setIA (setIidr O_C).
have outer : (F `&` C) `\` O = F `&` (C `\` O) by rewrite /setD setIA.
have [open_mass closed_mass] := allard_plane_disk_volume r0.
rewrite inner outer open_mass closed_mass in split_mass.
pose a := (alpha*r^+k)%:E.
pose b := H (F `&` (C `\` O)).
have cancel_volume := congr1 (fun t : \bar R => (t-a)%E) split_mass.
change ((a-a)%E = (a+b-a)%E) in cancel_volume.
by rewrite subee // (addeC a b) addeK // in cancel_volume.
Qed.

Lemma allard_plane_projection_jacobian_one : euclidean_linear_jacobian k (hom_comp P P) = 1.
Proof.
have [u [s [_ frame_s orthogonal_s values_s [_ fixed_s]]]] :=
  orthogonal_projector_frame_map (projection_grassmannP T).
rewrite {2}frame_s (jacobian_frame_projector_factor P orthogonal_s values_s).
have -> : hom_comp P (hom_of_linear s) = hom_of_linear s.
  apply: hom_ext=> x; rewrite hom_compE.
  change (P (s x) = s x); exact: fixed_s.
apply: (@euclidean_orthogonal_top_jacobian_one R k n (hom_of_linear s)).
by move=> x y; exact: orthogonal_s.
Qed.

End PlaneDiskVolume.
