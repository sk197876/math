(** Allard (1972), proof of 6.3, pp. 457–458. The
    large comparison ball has the limiting plane mass,
    and the part of the small comparison ball outside
    the thin region has vanishing mass. Use the compact
    half of 2.6(2)(c) for both bounds. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals ereal topology normedtype sequences lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  Hom NormMetricScaleContinuity MetricSubsetBackground EuclideanClosedBallCompact EuclideanBallVolume
  MetricClosedBalls CoveringFamilyUP HausdorffMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalWeightRegularity AllardLocalWeightWeakBounds
  AllardCompactnessPlaneLimit AllardPlaneDiskVolume AllardWeakTopology AllardExtendedLimits
  AllardOrthogonalProjectors AllardOrthogonalComplement AllardProjectionGapDecomposition
  AllardCountableDense.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessWeakData.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation H := (@hausdorff_measure R X k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation F := [set x : X | P x = x].
Local Notation Tp := (orthogonal_projector_perp P).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation mu W := (@local_varifold_weight R n k U W).
Variables (V_ : nat -> set L -> \bar R) (V : set L -> \bar R) (d lambda gamma r : R).
Local Notation s := ((lambda-1)*r).
Local Notation K := (metric_closed_ball (0:X) s).
Local Notation D := (metric_closed_ball (0:X) (lambda*r)).
Local Notation S := (interior K `&` [set x : X | 2*N (Tp x) < gamma*r]).

Lemma allard_6_3_thin_region_open : open S.
Proof.
apply: openI (open_interior K) _.
have continuous_p : continuous (fun x : X => (Tp x : X)).
  apply: (@metric_fixed_lipschitz_continuous R X X _ 1 ler01)=> x y.
  rewrite !inner_metric_distanceE mul1r -linearB.
  exact: (allard_projector_nonexpansion (orthogonal_projector_idempotent (projection_grassmannP T))
    (orthogonal_projector_symmetric (projection_grassmannP T)) (x-y)).2.
have continuous_Tp : continuous (fun x : X => (N (Tp x) : R^o)).
  move=> x; exact: (continuous_comp (@continuous_p x) (@norm_continuous R X (Tp x))).
apply: (@open_comp X R^o (fun x => 2*N (Tp x)) [set y : R^o | y < gamma*r]); last exact: open_lt.
move=> x _.
have constant : (fun _ : X => (2 : R^o)) @ nbhs x --> (2 : R^o) by exact: cvg_cst.
exact: (cvgM constant (@continuous_Tp x)).
Qed.

Theorem allard_6_3_plane_weak_bounds :
  (0 < k)%N -> 0 < d -> 1 < lambda -> 0 < gamma -> 0 < r -> open U -> D `<=` U ->
  (forall i, allard_local_varifold (V_ i)) -> allard_local_varifold V ->
  (forall B, V B = (d%:E * @set_varifold R n k F (inc @` B))%E) ->
  (V_ : nat -> allard_weak_space R L) @ \oo --> (V : allard_weak_space R L) ->
  limn_esup (fun i => mu (V_ i) (K `\` S)) = 0%E /\
  exists i0, forall i, (i0 <= i)%N -> (mu (V_ i) D <= (d*lambda^+k.+1*alpha*r^+k)%:E)%E.
Proof.
move=> k0 d0 lambda1 gamma0 r0 open_U D_U is_V_ is_V plane weak.
have lambda0 := lt_trans ltr01 lambda1.
have s0 : 0 < s by rewrite mulr_gt0 ?subr_gt0.
have R0 : 0 < lambda*r by rewrite mulr_gt0.
have K_U : K `<=` U.
  move=> x Kx; apply: D_U; apply: le_trans Kx _.
  rewrite mulrBl mul1r; lra.
have [_ upper] := @allard_local_weight_weak_bounds R n k U V_ V open_U is_V_ is_V weak.
have value C : C `<=` U -> mu V C = (d%:E * H (F `&` C))%E.
  exact: (@allard_6_3_plane_limit_weight R n k T U d V k0 plane C).
split.
- have compact_K := @euclidean_closed_metric_ball_compact R n 0 s.
  have compact_lost : compact (K `\` S).
    apply: (subclosed_compact _ compact_K); last by move=> x [].
    change (closed (K `&` ~` S)).
    apply: closedI; first exact: (@metric_closed_ball_closed R X (0:X) s).
    exact: (open_closedC allard_6_3_thin_region_open).
  have inside_lost : K `\` S `<=` U by move=> x [Kx _]; exact: K_U.
  have null_lost : mu V (K `\` S) = 0%E.
    rewrite (value _ inside_lost).
    have null_disk := @allard_plane_disk_boundary_null R n k T s s0.
    have null_F : H (F `&` (K `\` S)) = 0%E.
      apply: (measure_null_subset (@hausdorff_measure_is_measure R X k) _ null_disk)=> x [Fx [Kx outside]].
      split=> //; split=> // Ox; apply: outside; split.
      + exact: (allard_open_ball_inside_closed_interior Ox).
      + change (P x = x) in Fx.
        change (is_true (2 * N (Tp x) < gamma*r)).
        by rewrite orthogonal_projector_perpE Fx subrr inner_norm0 mulr0 mulr_gt0.
    by rewrite null_F mule0.
  apply/le_anti/andP; split.
  + rewrite -null_lost; exact: upper.
  + rewrite limn_esupE; apply: le_ereal_inf_tmp=> _ [N0 _ <-].
    have nonnegative := measure_nonnegative (allard_local_weight_is_measure (is_V_ N0)) (K `\` S).
    apply: le_trans nonnegative _.
    apply: ereal_sup_ubound; exists N0; first exact: leqnn.
    by [].
- have D_lim := upper D (@euclidean_closed_metric_ball_compact R n 0 (lambda*r)) D_U.
  rewrite (value D D_U) (allard_plane_disk_volume T R0).2 -EFinM in D_lim.
  have strict : ((d*(alpha*(lambda*r)^+k))%:E < (d*lambda^+k.+1*alpha*r^+k)%:E)%E.
    rewrite lte_fin exprMn exprS.
    have positive : 0 < d*lambda^+k*alpha*r^+k.
      by rewrite !mulr_gt0 ?exprn_gt0 ?(euclidean_unit_ball_volumeE R k).2.
    have left_scalar : d*(alpha*(lambda^+k*r^+k)) = d*lambda^+k*alpha*r^+k by ring.
    have right_scalar : d*(lambda*lambda^+k)*alpha*r^+k = lambda*(d*lambda^+k*alpha*r^+k) by ring.
    by rewrite left_scalar right_scalar -[ltLHS]mul1r ltr_pM2r.
  have [i0 _ eventually] := limn_esup_lt (le_lt_trans D_lim strict).
  exists i0=> i ge_i; exact: ltW (eventually i ge_i).
Qed.

End CompactnessWeakData.
