(** Menne (2010), proof of 3.7, p. 383.
    A plane at height d cuts a ball of radius r in an
    intrinsic disk of radius sqrt(r^2-d^2). An orthonormal
    parametrisation computes the volume, including a
    tangent plane to the closed ball at d=r. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom TensorUP Bilinear InnerProductUP InnerNormedTopology CoveringFamilyUP
  EuclideanBallVolume EuclideanClosedBallVolume EuclideanHausdorffLebesgue
  HausdorffMeasure HausdorffIsometricEmbedding MeasureUP MeasureBasic MetricClosedBalls
  RealPower RealPowerContinuity RealPowerNaturalHausdorff.
From Allard Require Import AllardGrassmann AllardOrthogonalComplement AllardPlaneDiskVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryLayerBallVolume.
Variables (R : realType) (n k : nat).
Local Notation IP t := (@euclidean_inner_productP R t).
Local Notation E t := (R_n R t).
Local Notation X t := (inner_metric_space (IP t)).
Local Notation N t := (inner_norm (IP t)).
Local Notation H := (@hausdorff_measure R (X n) k).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom (E n) (E n)).
Variable y : X n.
Local Notation d := (N n y).
Local Notation L := [set x : X n | P (x-y) = x-y].
Local Notation B t r := (@metric_open_ball R (X t) 0 r).
Local Notation C t r := (@metric_closed_ball R (X t) 0 r).
Local Notation power r := (real_power (r^+2-d^+2) (k%:R/2)).

Theorem menne_3_7_stationary_layer_ball_volume (r : R) :
  (0 < k)%N -> P y = 0 -> 0 < r ->
  H (L `&` C n r) = (alpha * (if d <= r then power r else 0))%:E /\
  H (L `&` B n r) = (alpha * (if d < r then power r else 0))%:E.
Proof.
move=> k0 kernel_y r0.
have [s [a [inverse isometry factor fixed _]]] := @allard_plane_isometric_coordinates R n k T.
pose f (u : X k) : X n := y + s u.
pose g (x : X n) : X k := a (x-y).
have gf : cancel f g.
  move=> u; change (a (y+s u-y) = u).
  by rewrite (addrC y (s u)) addrK inverse.
have dist u v : mdist (f u) (f v) = mdist u v.
  have same := isometry u v.
  rewrite !inner_metric_distanceE in same.
  by rewrite !inner_metric_distanceE /f opprD addrACA subrr add0r; exact: same.
have replace_normal : orthogonal_projector_perp P y = y.
  by rewrite orthogonal_projector_perpE kernel_y subr0.
have radius u : mdist (0 : X n) (f u)^+2 = mdist (0 : X k) u ^+ 2 + d^+2.
  have perpendicular : @euclidean_inner_product R n (s u) y = 0.
    rewrite -{1}(fixed u) -replace_normal.
    exact: (orthogonal_projector_perp_orthogonal (projection_grassmannP T)).
  have symmetric : @euclidean_inner_product R n y (s u) = 0.
    by rewrite (inner_symmetric (IP n) y) perpendicular.
  have at_zero : mdist (0:X n) (s u) = mdist (0:X k) u.
    by rewrite -[0 in LHS](linear0 s) isometry.
  rewrite -at_zero !inner_metric_distanceE !sub0r !inner_normN /f !inner_norm_sqr.
  rewrite (bilDl (inner_bilinear (IP n))) !(bilDr (inner_bilinear (IP n))).
  by rewrite perpendicular symmetric addr0 add0r addrC.
have image q : f @` [set u : X k | q (mdist (0:X n) (f u))] =
    L `&` [set x : X n | q (mdist (0:X n) x)].
  apply/seteqP; split=> x.
  - move=> [u qu <-]; split; last exact: qu.
    change (P (y+s u-y) = y+s u-y).
    by rewrite (addrC y (s u)) addrK fixed.
  - move=> [on_plane qx].
    have same : f (g x) = x by rewrite /f /g -factor on_plane addrC subrK.
    exists (g x); last by symmetry.
    by change (q (mdist (0:X n) (f (g x)))); rewrite same.
have image_closed : f @` [set u : X k | mdist (0:X n) (f u) <= r] = L `&` C n r.
  exact: (image (fun t => t <= r)).
have image_open : f @` [set u : X k | mdist (0:X n) (f u) < r] = L `&` B n r.
  exact: (image (fun t => t < r)).
have d0 := inner_norm_nonnegative (IP n) y.
have mass_profile (h : R) : 0 <= h ->
    real_power (h^+2) (k%:R/2) = h^+k.
  move=> h0; rewrite real_power_square_half //; last by rewrite ltr0n.
  exact: real_power_natural_exponent.
split.
- case: (leP d r)=> [dr|rd].
  + pose h := Num.sqrt (r^+2-d^+2).
    have nonnegative : 0 <= r^+2-d^+2 by rewrite subr_ge0 (ler_sqr d0 (ltW r0)).
    have h0 : 0 <= h by rewrite /h sqrtr_ge0.
    have h_sq : h^+2 = r^+2-d^+2 by rewrite /h sqr_sqrtr.
    have roots : [set u : X k | mdist (0:X n) (f u) <= r] = C k h.
      apply/seteqP; split=> u; change
        (mdist (0:X n) (f u) <= r -> mdist (0:X k) u <= h) ||
        change (mdist (0:X k) u <= h -> mdist (0:X n) (f u) <= r);
        rewrite -(ler_sqr (mdist_ge0 (0:X n) (f u)) (ltW r0))
          -(ler_sqr (mdist_ge0 (0:X k) u) h0) radius h_sq; lra.
    rewrite -image_closed roots
      (@hausdorff_isometric_embedding_invariance R (X k) (X n) f g gf dist)
      (euclidean_hausdorff_spherical_lebesgue _).1
      (@euclidean_closed_ball_normalized_volume R k 0 h h0).
    by rewrite -{1}(mass_profile h h0) h_sq.
  + have empty : [set u : X k | mdist (0:X n) (f u) <= r] = set0.
      apply/seteqP; split=> // u condition.
      have low : (r^+2 < d^+2) by rewrite (ltr_sqr (ltW r0) d0).
      change (is_true (mdist (0:X n) (f u) <= r)) in condition.
      rewrite -(ler_sqr (mdist_ge0 (0:X n) (f u)) (ltW r0)) radius in condition.
      have sq := sqr_ge0 (mdist (0:X k) u).
      have size : d^+2 <= mdist (0:X k) u ^+2+d^+2 by rewrite lerDr.
      by move: (lt_le_trans low (le_trans size condition)); rewrite ltxx.
    by rewrite -image_closed empty image_set0 measure_empty ?mulr0 //; exact: hausdorff_measure_is_measure.
- case: (ltP d r)=> [dr|rd].
  + pose h := Num.sqrt (r^+2-d^+2).
    have positive : 0 < r^+2-d^+2 by rewrite subr_gt0 (ltr_sqr d0 (ltW r0)).
    have h0 : 0 < h by rewrite /h sqrtr_gt0.
    have h_sq : h^+2 = r^+2-d^+2 by rewrite /h sqr_sqrtr ?ltW.
    have roots : [set u : X k | mdist (0:X n) (f u) < r] = B k h.
      apply/seteqP; split=> u; change
        (mdist (0:X n) (f u) < r -> mdist (0:X k) u < h) ||
        change (mdist (0:X k) u < h -> mdist (0:X n) (f u) < r);
        rewrite -(ltr_sqr (mdist_ge0 (0:X n) (f u)) (ltW r0))
          -(ltr_sqr (mdist_ge0 (0:X k) u) (ltW h0)) radius h_sq; lra.
    rewrite -image_open roots
      (@hausdorff_isometric_embedding_invariance R (X k) (X n) f g gf dist)
      (euclidean_hausdorff_spherical_lebesgue _).1.
    have Hr := @euclidean_ball_measure R k (0:E k) h h0.
    have equiv : B k h = [set u : X k | `|u-0| < h].
      by apply/seteqP; split=> u; rewrite /metric_open_ball /= metric_sym
        inner_metric_distanceE inner_norm_topologyE.
    by rewrite equiv Hr -{1}(mass_profile h (ltW h0)) h_sq.
  + have empty : [set u : X k | mdist (0:X n) (f u) < r] = set0.
      apply/seteqP; split=> // u condition.
      have low : (r^+2 <= d^+2) by rewrite (ler_sqr (ltW r0) d0).
      change (is_true (mdist (0:X n) (f u) < r)) in condition.
      rewrite -(ltr_sqr (mdist_ge0 (0:X n) (f u)) (ltW r0)) radius in condition.
      have sq := sqr_ge0 (mdist (0:X k) u).
      have size : d^+2 <= mdist (0:X k) u ^+2+d^+2 by rewrite lerDr.
      by move: (le_lt_trans low (le_lt_trans size condition)); rewrite ltxx.
    by rewrite -image_open empty image_set0 measure_empty ?mulr0 //; exact: hausdorff_measure_is_measure.
Qed.

Corollary menne_3_7_stationary_layer_no_boundary_mass (r : R) :
  (0 < k)%N -> P y = 0 -> 0 < r ->
  H (L `&` C n r) = H (L `&` B n r).
Proof.
move=> k0 kernel_y r0.
have [closed_volume open_volume] := menne_3_7_stationary_layer_ball_volume k0 kernel_y r0.
rewrite closed_volume open_volume.
case: (leP d r)=> [near|far]; last by rewrite (le_gtF (ltW far)).
case: (ltP d r)=> [inside|edge]; first by [].
have same : d = r by apply/eqP; rewrite eq_le near edge.
have exp_nonzero : (k%:R/2 : R) != 0 by rewrite gt_eqF ?divr_gt0 ?ltr0n.
by rewrite same subrr (real_power_zero_base exp_nonzero).
Qed.

End StationaryLayerBallVolume.
