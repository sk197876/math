(** Allard (1972), end of the proof of 5.3, p. 450.
    The common plane of the ellipsoids carries the
    stationary varifold throughout the open ball.
    The flat constancy theorem then gives its weight
    throughout that ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities InnerConvex
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MetricDensities
  EuclideanBallVolume MeasureUP MeasureBasic MeasurePushforward
  MeasureAlmostUP MeasureAlmostBasic MeasureSupport PartialFunctionUP HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalWeightRegularity AllardLocalFirstVariation
  AllardLocalFiniteAmbient AllardStationaryEllipsoid AllardStationaryEllipsoidPlanes
  AllardStationaryPlaneAgreement AllardStationaryFlatRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryPlaneWeight.
Variables (R : realType) (n k : nat) (r : R).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation GA := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation H := (@hausdorff_measure R X k).
Local Notation U := (metric_open_ball (0:X) r).
Local Notation ellipsoid := (@allard_5_3_ellipsoid R n r).
Local Notation plane := (@allard_5_3_affine_plane R n k).
Local Notation F T := [set x : X | (set_val (T : GA) : Hom E E) x = x].
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation C := (@metric_closed_ball R X).
Variable V : set L -> \bar R.
Local Notation W := (@allard_local_to_ambient R n k U V).
Local Notation mu := (varifold_weight W).
Local Notation eta := (@allard_local_total_first_variation R n k U V).

Theorem allard_5_3_weight_of_homothety :
  0 < r -> allard_local_varifold V -> eta U = 0%E -> (mu U < +oo)%E ->
  measure_support mu (0:X) ->
  (forall (b : X) u lambda, C b u `<=` U -> 0 < lambda < 1 ->
    mu (C (lambda *: b) (lambda*u)) = ((lambda^+k)%:E * mu (C b u))%E) ->
  measure_almost_everywhere_on mu U [set a : X | exists c : R,
    partial_function_graph (metric_density k mu) a c%:E /\ fine (mu U) <= c*alpha*r^+k] ->
  exists (T : GA) (c : R), [ /\ 0 < c,
    forall A, A `<=` U -> mu A = (c%:E * H (F T `&` A))%E &
    measure_almost_everywhere_on W (pi @^-1` U) [set z : GB | z.2 = T /\ F T z.1] ].
Proof.
move=> r0 is_V stationary finite_mu support_0 conical density.
have open_U : open U := metric_open_ball_open (0:X) r.
have origin_U : U 0 by change (mdist (0:X) 0 < r); rewrite mdistxx.
have finite_V : (V setT < +oo)%E.
  have equal : mu U = V setT.
    rewrite /varifold_weight /allard_local_to_ambient /measure_pushforward.
    congr V; by apply/seteqP; split=> // x _; exact: set_valP.
  by rewrite -equal.
have is_W := allard_finite_local_to_ambient_varifold open_U is_V finite_V.
have fibres := @allard_5_3_ellipsoid_planes R n k r V r0 is_V stationary finite_mu
  support_0 conical density.
have measure_W := varifold_measure is_W.
have ellipsoid_constancy : measure_almost_everywhere_on W (pi @^-1` U)
    [set z : GB | plane z 0 /\ exists d : R, 0 < d /\
      forall A, A `<=` ellipsoid z.1 -> mu A = (d%:E * H (plane z `&` A))%E].
  apply: (measure_null_subset measure_W _ fibres)=> z [Uz bad]; split=> //.
  move=> [through_0 carried]; apply: bad; split=> //.
  have eq_plane := @allard_5_3_affine_plane_through_origin R n k z through_0.
  rewrite eq_plane in carried *.
  exact: (@allard_5_3_flat_restriction_mass R n k z.2 U (ellipsoid z.1) V
    (@allard_5_3_ellipsoid_open R n r z.1) (@allard_5_3_ellipsoid_convex R n r z.1)
    (@allard_5_3_ellipsoid_centre R n r z.1 Uz) (@allard_5_3_ellipsoid_inside R n r z.1)
    is_V finite_mu stationary support_0 carried).
have [T common] := @allard_5_3_common_plane R n k W r r0 is_W support_0 ellipsoid_constancy.
have carried_U : measure_almost_everywhere_on mu U (F T).
  change (W (pi @^-1` (U `\` F T)) = 0%E).
  apply: (measure_null_subset measure_W _ common)=> z [Uz outside]; split=> //.
  by move=> [_ through]; exact: outside through.
have convex_U : is_inner_convex U.
  move=> x y Ux Uy t t0 t1.
  change (is_true (mdist (0:X) x < r)) in Ux.
  change (is_true (mdist (0:X) y < r)) in Uy.
  change (is_true (mdist (0:X) ((1-t)*:x+t*:y) < r)).
  rewrite !inner_metric_distanceE !sub0r !inner_normN in Ux Uy *.
  have s0 : 0 <= 1-t by rewrite subr_ge0.
  have bound := inner_norm_triangle IP ((1-t)*:x) (t*:y).
  rewrite !inner_normZ (ger0_norm s0) (ger0_norm t0) in bound.
  apply: le_lt_trans bound _.
  case: (eqVneq t 0)=> [->|tn].
  - by rewrite subr0 mul1r mul0r addr0.
  - have tp : 0 < t by rewrite lt_neqAle eq_sym tn t0.
    have scaled : t*N y < t*r by rewrite ltr_pM2l.
    have small := ler_ltD (ler_wpM2l s0 (ltW Ux)) scaled.
    by rewrite -mulrDl subrK mul1r in small.
have [c [c0 law]] := @allard_5_3_flat_restriction_mass R n k T U U V open_U convex_U
  origin_U (@subset_refl X U) is_V finite_mu stationary support_0 carried_U.
by exists T, c.
Qed.

End StationaryPlaneWeight.
