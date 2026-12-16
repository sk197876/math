(** Menne (2010), proof of Lemma 3.15(6), observations (i) and
    (ii), p. 397. For each inset ball use (4) on the full fibre
    over its selected point. Apply 3.12(1) to that fibre at
    twelve times the selected radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm Hom MetricClosedBalls CoveringFamilyUP MeasureSupport MetricSetDistanceUP
  MetricDensities PartialFunctionUP MeasureUP MeasureBasic MeasureRestriction
  EuclideanLebesgueDimensions EuclideanBallVolume.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement Approximation315PlaneSupport.
From Menne2012 Require Import Lemma57Statement Lemma57Geometry ProjectionPairGeometry
  Approximation315Function Approximation315HeightNear Approximation315HeightCoverGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HeightPlaneCover.
Variables (R : realType) (n m Q : nat).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation E := (R_n R (n+m)).
Local Notation X := (inner_metric_space (IP (n+m))).
Local Notation Y0 := (inner_metric_space (IP n)).
Local Notation Z := (inner_metric_space (IP m)).
Local Notation N := (inner_norm (IP (n+m))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation omega := (euclidean_unit_ball_volume R n).
Variables (T : projection_grassmann R (n+m) n)
  (pi : Hom E (R_n R n)) (sigma : Hom E (R_n R m)).
Hypothesis projections : menne_3_14_projections T pi sigma.
Local Notation Tm := (set_val T : Hom E E).
Variables (mu : set X -> \bar R) (A H : set X) (a : X) (r lambda L : R).
Local Notation Y := (menne_3_15_Y mu pi A Q a r).
Local Notation f := (menne_3_15_f mu pi sigma A Q).
Local Notation Xs y := (menne_3_15_positive_fibre mu pi A y).
Local Notation psi := (measure_restrict mu H).
Local Notation base := (metric_closed_ball (pi a : Y0) r).
Variables (S : menne_multiple_point_space Z Q) (d : X -> R).
Local Notation g := (fun y : Y0 => menne_matching_distance (f y) S).

Lemma menne_3_15_height_plane_full_fibre :
  is_metric_set_distance (measure_support (menne_qvalued_plane sigma S)) d ->
  [set (pi x, sigma x) | x in H `&` (pi : X -> Y0) @^-1` Y] = menne_qvalued_graph Y f ->
  forall x, H x -> Y (pi x) -> A x /\ d x <= g (pi x).
Proof.
move=> distance graph x Hx Yx.
have at_graph : menne_qvalued_graph Y f (pi x, sigma x).
  by rewrite -graph; exists x; split.
have atom : menne_qpoint_support (f (pi x)) (sigma x : Z) := at_graph.2.
have [z [Az pz] sz] := menne_3_15_f_support Yx atom.
have zx : z = x := menne_fibre_injective projections pz sz.
split; first by rewrite -zx.
have transverse : N ((x-x)-Tm (x-x)) <= (0:R)*N (Tm (x-x)).
  by rewrite subrr linear0 subr0 inner_norm0 mul0r.
have bound := @menne_3_15_height_near R n m Q T pi sigma projections (f (pi x)) S d distance x x 0 atom transverse.
by move: bound; rewrite mul0r add0r.
Qed.

Theorem menne_3_15_height_plane_cover (c y : Y0) (t : R) :
  is_measure mu -> 0 <= L <= 1 -> 0 < t <= lambda/6*r ->
  (metric_closed_ball c t `&` Y) y ->
  is_metric_set_distance (measure_support (menne_qvalued_plane sigma S)) d ->
  (forall x, H x -> forall z, Y z -> metric_closed_ball (pi x : Y0) (lambda*r) z ->
    exists2 w, A w /\ pi w = z &
      (exists k : nat, (0 < k)%N /\ partial_function_graph (metric_density n mu) w (k%:R)%:E) /\
      N ((w-x)-Tm (w-x)) <= L*N (Tm (w-x))) ->
  (mu (\bigcup_(x in Xs y) metric_closed_ball x (12*t)) <= ((Q%:R+1)*omega*(12*t)^+n)%:E)%E ->
  let EE := metric_closed_ball c (5*t) `&` base in
  (forall x, H x -> EE (pi x) -> d x <= 6*L*t+g y) /\
  (psi ((pi : X -> Y0) @^-1` EE) <= (((Q%:R+1)*(12:R)^+n)%:E) * Leb (metric_closed_ball c t))%E.
Proof.
move=> measure_mu L_range /andP [t0 t_le] in_ball distance point mass.
have t_small : 6*t <= lambda*r.
  have normalized : lambda/6*r = (lambda*r)/6 by ring.
  by move: t_le; rewrite normalized ler_pdivlMr ?ltr0n // mulrC.
have p_fibre z : Xs y z -> pi z = y by move=> [[_ ->]].
have y_full := in_ball.2.
have nearby x : H x -> mdist (pi x : Y0) y <= lambda*r ->
    exists2 w, Xs y w & N ((w-x)-Tm (w-x)) <= L*N (Tm (w-x)).
  move=> Hx close.
  have [w fw [[k [k0 density_w]] transverse]] := point x Hx y y_full close.
  exists w; last exact: transverse.
  split; first exact: fw.
  have [upper_w density_fibre] := menne_3_15_Y_theta y_full fw.
  have same := partial_function_single_valued density_fibre density_w.
  by rewrite upper_w same lte_fin ltr0n.
have d_near x z : Xs y z -> N ((z-x)-Tm (z-x)) <= L*N (Tm (z-x)) ->
    d x <= L*mdist (pi x : Y0) (pi z)+g y.
  move=> [fz upper_z] transverse.
  have [upper_natural _] := menne_3_15_Y_theta y_full fz.
  have count_positive : (0 < menne_3_15_theta mu z)%N by move: upper_z; rewrite upper_natural lte_fin ltr0n.
  have atom : menne_qpoint_support (f y) (sigma z : Z).
    by rewrite /menne_qpoint_support /= (menne_3_15_f_at projections y_full fz).
  exact: (@menne_3_15_height_near R n m Q T pi sigma projections (f y) S d distance x z L atom transverse).
have [height local_mass] := @menne_3_15_height_enlarged_ball R n m Q T pi sigma projections
  mu H Y (fun z => Xs z) (pi a) c y r t lambda L d g measure_mu L_range t0 t_small in_ball
  p_fibre nearby (fun x z _ Hz transverse => d_near x z Hz transverse) mass.
split; last exact: local_mass.
by move=> x Hx near; apply: height; split.
Qed.

End HeightPlaneCover.
