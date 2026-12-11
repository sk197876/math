(** Giusti (2003), section 8.5 and section 10.3, the regular
    boundary argument.  A physical ball at the pole pulls back
    into a flat half-cube of three times the radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateSplit
  FiniteCoordinates EuclideanCoordinateMetric InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric EuclideanNormClosedBalls MetricClosedBalls
  LipschitzUP EuclideanLebesgueDimensions MeasureUP MeasureFiniteClosure
  ClassOneWeakHarmonic CoveringFamilyUP EllipticInwardBalls NormDifferentialUP MeasureRestriction.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryHalfBall
  BallBoundaryChartLipschitz BallBoundaryChartImage BoundaryHalfCube BoundaryBallRestrictedMass.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPoleCubeGeometry.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hT := (@euclidean_inner_productP R n).
Local Notation E := (inner_metric_space hX).
Local Notation L := (inner_metric_space hT).
Local Notation NX := (inner_norm hX).
Local Notation tl := (@coordinate_tail R n).
Local Notation hd := (@coordinate_head R n).
Local Notation split0 := (@euclidean_split R n).
Local Notation join := (@euclidean_join R n).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Local Notation p := (chart (0:X)).
Local Notation B s := (metric_open_ball p s `&` metric_open_ball (0:E) r).
Local Notation fball s := [set x : E | NX x < s].
Local Notation half := [set x : E | 0 < hd x].
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).

Local Lemma giusti_10_13_pole_tail_zero : tl p=0.
Proof.
rewrite giusti_8_5_ball_boundary_chart_tail.
by apply/ffunP=> i; rewrite /coordinate_tail !ffunE.
Qed.

Lemma giusti_10_13_pole_small_strip : small p.
Proof.
change (is_true (`|(tl (chart (0:X)) : L)| < r/2)).
by rewrite giusti_10_13_pole_tail_zero normr0 divr_gt0 ?ltr0n.
Qed.

Theorem giusti_10_13_pole_ball_chart_half_cube s :
  0 < s -> 3*s < r/2 ->
  measure_measurable Leb (B s) /\ B s `<=` small /\
  chart @` (B s) `<=` (half `&` fball (3*s)) /\ chart @` (B s) `<=` Q (3*s).
Proof.
move=> hs hsR.
have h3 : 0 < (3:R) by rewrite ltr0n.
have hS : s < r/2.
  apply: le_lt_trans _ hsR.
  rewrite -{1}(mul1r s) (ler_pM2r hs).
  by rewrite ler1n.
have hMeas : measure_measurable Leb (B s) :=
  @measure_measurable_intersection R E Leb hLeb _ _
    (@elliptic_open_ball_measurable R m p s) (@elliptic_open_ball_measurable R m 0 r).
have hp := giusti_10_13_pole_small_strip.
have hT0 := giusti_10_13_pole_tail_zero.
have hBounds x (hx : B s x) : NX (x-p) < s /\ `|x:E| < r.
  move: hx=> [hx hx0]; split.
  - by move: hx; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
  by move: hx0; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0 inner_norm_topologyE.
have hSmall x (hx : B s x) : small x.
  have h0 := lt_trans (hBounds x hx).1 hS.
  rewrite -inner_norm_topologyE in h0.
  pose y := split0 (x-p).
  have hJ : `|join y:E| < r/2 by rewrite /y euclidean_splitK.
  have [hT _] := @giusti_8_5_flat_half_ball_coordinates R n r y.1 y.2 hJ.
  change (is_true (`|(tl (x-p) : L)| < r/2)) in hT.
  by move: hT; rewrite (Federer.Bilinear.linB (@coordinate_tail_linear R n)) hT0 subr0.
have hFlat x (hx : B s x) : half (chart x) /\ fball (3*s) (chart x).
  have hL := (@giusti_8_5_ball_chart_lipschitz R n r hr).2 x p (hSmall x hx) hp.
  rewrite !inner_metric_distanceE giusti_8_5_ball_boundary_chart_involutive subr0 in hL.
  have h3S : 3*NX (x-p) < 3*s by rewrite (ltr_pM2l h3); exact: (hBounds x hx).1.
  have hC := le_lt_trans hL h3S.
  split; last exact hC.
  pose y := split0 (chart x).
  have hJ : `|join y:E| < r/2 by rewrite /y euclidean_splitK inner_norm_topologyE; exact: lt_trans hC hsR.
  have h := @giusti_8_5_ball_boundary_chart_half_ball R n r hr y.1 y.2 hJ.
  rewrite /y euclidean_splitK giusti_8_5_ball_boundary_chart_involutive in h.
  change (is_true (0 < hd (chart x))).
  rewrite -h.
  exact: (hBounds x hx).2.
split; first exact hMeas.
split; first exact hSmall.
split; first by move=> y [x hx <-]; exact: hFlat x hx.
move=> y [x hx <-] i; have [hh hf] := hFlat x hx.
have hI := @euclidean_coordinate_norm_bound R m i (chart x).
have hi := le_lt_trans hI hf.
have hUp := le_lt_trans (ler_norm _) hi.
apply/andP; split; last exact hUp.
case: (eqVneq i ord0)=> [->|hi0].
- exact hh.
rewrite ltrNl.
have hn := ler_norm (-chart x i).
rewrite normrN in hn.
exact: le_lt_trans hn hi.
Qed.
Lemma giusti_10_13_pole_ball_interiors s x : B s x -> norm_domain_interior NX (B s) x.
Proof.
move=> [hx hx0].
have [a [ha hA]] := @elliptic_euclidean_ball_interior R m p s x hx.
have [b [hb hB]] := @elliptic_euclidean_ball_interior R m (0:E) r x hx0.
exists (Order.min a b); split; first by rewrite lt_min ha hb.
move=> v; rewrite lt_min=> /andP[hva hvb].
by split; [exact: hA v hva | exact: hB v hvb].
Qed.

Lemma giusti_10_13_pole_ball_mass s :
  exists mass, 0 <= mass /\ (measure_restrict Leb (B s)) setT=mass%:E.
Proof.
apply: (@giusti_10_3_ball_restricted_mass R m r (B s) hr)=> x [_ hx].
by move: hx; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE subr0 inner_norm_topologyE.
Qed.
End BoundaryPoleCubeGeometry.
