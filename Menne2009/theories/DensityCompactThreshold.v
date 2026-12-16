(** Menne (2009), proof of 2.6. A uniform positive
    threshold on the variation in the unit ball follows
    by contradiction. With variation tending to zero,
    the radial mass lower bound and weak compactness
    force the limit to have unit-density mass or more. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanBallVolume MetricDensities
  MeasureUP MeasureAlmostUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation.
From Menne2009 Require Import DensityCompactLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DensityCompactThreshold.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation origin := (0%R : R_n R n).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Let unit_ball : set X := @metric_open_ball R X origin 1%R.
Local Notation U := unit_ball.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation weight V := (@local_varifold_weight R n k U V).
Local Notation variation V := (@allard_local_total_first_variation R n k U V).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation high V := [set x : X | (1 <= lower_metric_density k (weight V) x)%E].

Theorem menne2009_2_6_uniform_variation_threshold (M c : R) :
  0 <= M < alpha -> 0 < c ->
  exists e : R, 0 < e /\ forall V : set L -> \bar R,
    allard_local_varifold V -> measure_almost_everywhere_on (weight V) U (high V) ->
    (forall t, 0 < t < 1 -> ((c*t^+k)%:E <= weight V (@metric_closed_ball R X origin t))%E) ->
    (variation V U <= e%:E)%E -> (M%:E <= weight V U)%E.
Proof.
move=> /andP [M0 M_alpha] c0.
apply: contrapT=> no_threshold.
pose b := @harmonic R.
have bad i : exists V : set L -> \bar R,
    [/\ allard_local_varifold V, measure_almost_everywhere_on (weight V) U (high V),
      (forall t, 0 < t < 1 -> ((c*t^+k)%:E <= weight V (@metric_closed_ball R X origin t))%E),
      (variation V U <= (b i)%:E)%E & (weight V U <= M%:E)%E].
  apply: contrapT=> no_bad.
  apply: no_threshold; exists (b i); split; first exact: harmonic_gt0.
  move=> V is_V density radial small; rewrite leNgt; apply/negP=> smaller; apply: no_bad.
  by exists V; split=> //; exact: ltW.
have /choice [V_ hV] := bad.
have mass : alpha*1^+k <= M.
  apply: (@menne2009_2_6_stationary_limit_mass R n k origin 1 V_ b M c ltr01 M0 c0).
  - by move=> i; have [] := hV i.
  - by move=> i; have [] := hV i.
  - by move=> i; have [] := hV i.
  - exact: cvg_harmonic.
  - by move=> i; have [] := hV i.
  - by move=> i; have [] := hV i.
by move: mass; rewrite expr1n mulr1 leNgt M_alpha.
Qed.

End DensityCompactThreshold.
