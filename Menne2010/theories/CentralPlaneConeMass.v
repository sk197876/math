(** Menne (2010), proof of 3.2, p. 380.
    A plane through the centre contributes one
    full plane-ball volume to the strict cone
    when the centre of the moving ball is on
    the plane. The cone excludes its vertex. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerMetric InnerNorm InnerNormedTopology Hom Adjoint AdjointCriteria OrthogonalMaps
  HausdorffMeasure HausdorffIsometricEmbedding HausdorffCountableNull
  EuclideanHausdorffLebesgue EuclideanBallVolume
  MeasureBasic MeasureNullModification.
From Allard Require Import AllardGrassmann AllardProjectionFormula.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentralPlaneConeMass.
Variables (R : realType) (k n : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation Q := (@euclidean_inner_productP R k).
Local Notation X := (inner_metric_space P).
Local Notation Y := (inner_metric_space Q).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm P).
Local Notation HX := (@hausdorff_measure R X k).
Variable T : projection_grassmann R n k.
Local Notation L := (set_val T : Hom E E).
Local Notation plane := [set x : E | L x = x].

Theorem menne_central_plane_cone_mass (z : X) (r s : R) :
  (0 < k)%N -> plane z -> 0 < r -> s < 1 ->
  HX [set x : X | plane x /\ mdist z x < r /\ s*N x < N (L x)] =
    (euclidean_unit_ball_volume R k * r^+k)%:E.
Proof.
move=> positive_k fixed_z positive_r s_lt.
have [u [j [_ _ isometry_j _ [factor fixed]]]] :=
  orthogonal_projector_frame_map (projection_grassmannP T).
pose a := inner_adjoint Q P (@coordinate_basisP R k) j.
have cancel_ja : cancel (j : Y -> X) (a : X -> Y).
  exact: (orthogonal_iff_adjoint_left_inverse Q (inner_adjointP Q P (@coordinate_basisP R k) j)).1 isometry_j.
have preserves_distance x y : mdist (j x : X) (j y) = mdist (x : Y) y.
  rewrite !inner_metric_distanceE -linearB.
  exact: (@orthogonal_map_norm R (R_n R k) (R_n R n) _ _ Q P j isometry_j (x-y)).
have zE : j (a z) = z by rewrite -factor.
pose B : set Y := [set y | mdist (a z : Y) y < r].
pose S : set X := [set x | plane x /\ mdist z x < r].
have image_S : j @` B = S.
  apply/seteqP; split=> x.
  - move=> [y hy <-]; split; first exact: fixed.
    by rewrite -zE preserves_distance.
  - move=> [hx hxB]; exists (a x).
    + rewrite /B; change (is_true (mdist (a z : Y) (a x) < r)).
      by rewrite -preserves_distance zE -factor hx.
    + by rewrite -factor hx.
have mass_S : HX S = (euclidean_unit_ball_volume R k * r^+k)%:E.
  rewrite -image_S (@hausdorff_isometric_embedding_invariance R Y X j a
    cancel_ja preserves_distance k B).
  rewrite (euclidean_hausdorff_spherical_lebesgue B).1.
  have distanceE y : mdist (a z : Y) y = `|y-a z|.
    by rewrite inner_metric_distanceE inner_norm_topologyE -[a z-y]opprB inner_normN.
  have ballE : B = [set y : Y | `|y-a z| < r].
    by apply/seteqP; split=> y; rewrite /B /= distanceE.
  by rewrite ballE euclidean_ball_measure.
rewrite -mass_S.
have measure_H := @hausdorff_measure_is_measure R X k.
have zero_vertex : HX [set 0 : X] = 0%E.
  exact: hausdorff_positive_degree_singleton_zero positive_k.
apply: (@measure_null_modification_value R X HX measure_H _ S [set 0 : X] zero_vertex).
move=> x nonzero; split.
- by move=> [hx [hx_ball _]]; split.
- move=> [hx hx_ball]; split=> //; split=> //.
  have N_pos : 0 < N x by rewrite inner_norm_gt0; apply/eqP.
  change (is_true (s*N x < N (L x))).
  have h : s*N x < 1*N x by rewrite (ltr_pM2r N_pos).
  by rewrite hx; rewrite mul1r in h.
Qed.

End CentralPlaneConeMass.
