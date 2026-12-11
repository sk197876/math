(** Allard (1972), proof of 5.5(1), p. 451.
    The plane restrictions on concentric balls agree
    on a neighbourhood of the origin. Their coefficients
    are the original density, by the ball mass formula.
    Increasing radii give the whole tangent varifold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness Hom MetricDensities
  MetricClosedBalls CoveringFamilyUP EuclideanBallVolume HausdorffMeasure
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureScaleIntegral
  MeasureAlmostUP MeasureSupport MeasureContinuityBelow ExtendedRealBoundsUP
  ExtendedIncreasingLimitSupremum RadonBorelRegularity
  TopologicalBorel ContinuousBorelPreimages BorelRegularMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold
  AllardFirstVariation AllardTangentBallPlane AllardPlaneCarrier AllardPlaneDiskVolume
  AllardStationaryPlane AllardStationaryPlaneAgreement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentPlaneAssembly.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation H := (@hausdorff_measure R X k).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation U r := (@metric_open_ball R X (0 : X) r).
Local Notation F T := [set x : X | (set_val (T : GA) : Hom E E) x = x].
Local Notation plane T := (@set_varifold R n k (F T)).
Local Notation cut T r := (@set_varifold R n k (F T `&` U r)).
Variable W : set GB -> \bar R.
Variable d : R.
Local Notation mu := (varifold_weight W).

Theorem allard_5_5_assemble_tangent_plane :
  (0 < k)%N -> 0 < d -> is_varifold W -> is_stationary_first_variation W ->
  (forall r, 0 < r -> mu (U r) = (d*alpha*r^+k)%:E) -> measure_support mu (0:X) ->
  (forall r, 0 < r -> measure_almost_everywhere_on mu (U r)
    [set x : X | (d%:E <= lower_metric_density k mu x)%E]) ->
  exists T : GA, forall A, W A = (d%:E * plane T A)%E.
Proof.
move=> k0 d0 is_W stationary normalised support_0 lower.
have [measure_mu radon_mu] := allard_3_1 is_W.
have measure_W := varifold_measure is_W.
have regular_W := radon_borel_regular measure_W (varifold_radon is_W).
have alpha0 := (euclidean_unit_ball_volumeE R k).2.
have by_radius r : 0 < r -> exists T : GA,
    forall A : set GB, A `<=` pi @^-1` U r ->
      W A = (d%:E * cut T r A)%E.
  move=> r0.
  have [T [c [c0 density representation]]] :=
    @allard_5_5_tangent_plane_on_ball R n k W r d k0 r0 d0 is_W stationary
      (normalised r r0) support_0 (lower r r0).
  have rectifiable := @allard_5_3_plane_ball_rectifiable R n k r T k0.
  have cut_weight := @set_varifold_weight R n k (F T `&` U r) rectifiable.
  have weight := representation (pi @^-1` U r) (@subset_refl GB _).
  change (mu (U r) = (c%:E * varifold_weight (cut T r) (U r))%E) in weight.
  have volume := (@allard_plane_disk_volume R n k T r r0).1.
  have intersection : (F T `&` U r) `&` U r = F T `&` U r.
    by rewrite -setIA setIid.
  rewrite (normalised r r0) cut_weight /measure_restrict intersection volume -EFinM in weight.
  have nonzero : alpha*r^+k != 0 by rewrite mulf_neq0 ?gt_eqF ?exprn_gt0.
  have same : c = d.
    apply: (mulIf nonzero).
    by move: (EFin_inj weight); rewrite -mulrA=> /esym.
  by exists T=> A sub_A; rewrite -same; exact: representation.
have weight_of_plane r (T : GA) :
    (forall A : set GB, A `<=` pi @^-1` U r -> W A = (d%:E * cut T r A)%E) ->
    forall B, B `<=` U r -> mu B = (d%:E * H (F T `&` B))%E.
  move=> representation B B_U.
  have sub : pi @^-1` B `<=` pi @^-1` U r by move=> z Bz; exact: B_U.
  have value := representation _ sub.
  change (mu B = (d%:E * varifold_weight (cut T r) B)%E) in value.
  rewrite (@set_varifold_weight R n k _ (@allard_5_3_plane_ball_rectifiable R n k r T k0))
    /measure_restrict in value.
  have intersection : (F T `&` U r) `&` B = F T `&` B.
    by apply/seteqP; split=> x; [move=> [[Fx _] Bx] | move=> [Fx Bx]; split=> //; split; [exact: Fx|exact: B_U]].
  by rewrite intersection in value.
have [T0 representation_0] := by_radius 1 ltr01.
have fixed_plane r : 0 < r -> forall A, A `<=` pi @^-1` U r ->
    W A = (d%:E * cut T0 r A)%E.
  move=> r0 A sub_A.
  have [T representation] := by_radius r r0.
  have origin s : 0 < s -> U s (0:X).
    by move=> s0; change (mdist (0:X) (0:X) < s); rewrite mdistxx.
  have same := @allard_5_3_plane_agreement R n k mu T T0 (U r) (U 1) d d
    (@metric_open_ball_open R X 0 r) (origin r r0) (@metric_open_ball_open R X 0 1)
    (origin 1 ltr01) d0 (weight_of_plane r T representation)
    (weight_of_plane 1 T0 representation_0).
  by rewrite -same; exact: representation.
have cut_agree r A : A `<=` pi @^-1` U r -> cut T0 r A = plane T0 A.
  move=> sub_A.
  have rect := @allard_5_3_plane_ball_rectifiable R n k r T0 k0.
  have rect_plane := @allard_plane_carrier_rectifiable R n k T0 k0.
  rewrite (@allard_plane_varifold_graph R n k T0 _ rect (@subIsetl X (F T0) (U r)))
    (@allard_plane_varifold_graph R n k T0 _ rect_plane (@subset_refl X (F T0)))
    /measure_pushforward /measure_restrict.
  congr H; apply/seteqP; split=> x.
  - by move=> [[Fx Ux] Ax].
  - by move=> [Fx Ax]; split=> //; split=> //; exact: sub_A (x,T0) Ax.
have plane_V := set_varifold_is_varifold (@allard_plane_carrier_rectifiable R n k T0 k0).
have measure_plane := varifold_measure plane_V.
have regular_plane := radon_borel_regular measure_plane (varifold_radon plane_V).
exists T0=> A.
pose G i := pi @^-1` U (i.+1%:R).
have open_G i : open (G i).
  apply: open_comp; last exact: (@metric_open_ball_open R X 0 i.+1%:R).
  by move=> z _; exact: (@grassmann_bundle_point_continuous R n k z).
have mono i j : (i <= j)%N -> G i `<=` G j.
  move=> ij z Gi.
  have le : (i.+1%:R : R) <= j.+1%:R by rewrite ler_nat.
  exact: lt_le_trans Gi le.
have union : (\bigcup_i G i) = setT.
  apply/seteqP; split=> // z _.
  pose j := Num.Def.archi_bound (mdist (0:X) (pi z)).
  have bound : mdist (0:X) (pi z) < j%:R := archi_boundP (mdist_ge0 _ _).
  exists j=> //.
  change (is_true (mdist (0:X) (pi z) < j.+1%:R)).
  apply: lt_trans bound _.
  by rewrite ltr_nat.
pose N := measure_scale d (plane T0).
have measure_N := measure_scale_is_measure measure_plane d0.
have measurable_W i := borel_regular_open_measurable regular_W (open_G i).
have measurable_N i : measure_measurable N (G i).
  exact: (@measure_scale_measurable R GB (plane T0) measure_plane d (G i)
    (borel_regular_open_measurable regular_plane (open_G i))).
have Wlim := @measure_continuity_below R GB (measure_restrict W A)
  (measure_restrict_is_measure measure_W A) G
  (fun i => @measure_restrict_measurable R GB W A (G i) (measurable_W i)) mono.
have Nlim := @measure_continuity_below R GB (measure_restrict N A)
  (measure_restrict_is_measure measure_N A) G
  (fun i => @measure_restrict_measurable R GB N A (G i) (measurable_N i)) mono.
have values : (fun i => measure_restrict W A (G i)) = (fun i => measure_restrict N A (G i)).
  apply: funext=> i; rewrite /measure_restrict /N /measure_scale.
  have i0 : 0 < (i.+1%:R : R) by rewrite ltr0Sn.
  have sub : A `&` G i `<=` pi @^-1` U (i.+1%:R) := @subIsetr GB A (G i).
  by rewrite (fixed_plane _ i0 _ sub) (cut_agree _ _ sub).
rewrite union values /measure_restrict setIT in Wlim.
rewrite union /measure_restrict setIT in Nlim.
exact: (extended_real_supremum_unique
  (extended_increasing_limit_supremum Wlim) (extended_increasing_limit_supremum Nlim)).
Qed.

End TangentPlaneAssembly.
