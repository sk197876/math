(** Menne (2010), proof of 3.2, p. 380.
    The compact-ball lower bounds place the origin
    in the support of the limit. The central plane
    then contradicts the limiting open-cone bound
    whenever the limit has the plane description of 3.1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom EuclideanBallVolume HausdorffMeasure MeasureBasic MeasureUP MeasureSupport MeasureSupportUP
  MetricClosedBalls.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import CentralPlaneConeMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CentralPlaneConeContradiction.
Variables (R : realType) (k n : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation E := (R_n R n).
Local Notation N := (inner_norm P).
Local Notation H := (@hausdorff_measure R X k).
Local Notation omega := (euclidean_unit_ball_volume R k).
Variable mu : set X -> \bar R.
Variable T : projection_grassmann R n k.
Local Notation L := (set_val T : Hom E E).
Local Notation K := [set x : X | L x = x /\ mdist (0 : X) x < 1].

Theorem menne_central_plane_cone_contradiction (z : X) (r s delta : R) :
  (0 < k)%N -> is_measure mu -> L z = z ->
  0 < r -> mdist (0 : X) z + r <= 1 -> s < 1 -> 0 < delta ->
  (forall rho : R, 0 < rho -> rho < 1 ->
    ((delta * omega * rho^+k)%:E <= mu (@metric_closed_ball R X (0%R : X) rho))%E) ->
  (measure_support mu (0 : X) -> exists q : nat, (0 < q)%N /\
    forall A : set X, A `<=` K -> mu A = ((q%:R)%:E * H A)%E) ->
  (mu [set x : X | (mdist z x < r)%R /\ (s*N x < N (L x))%R] <=
    ((1-delta)*omega*r^+k)%:E)%E -> False.
Proof.
move=> positive_k measure_mu fixed_z positive_r ball_inside s_lt delta_pos
  lower_balls plane_description cone_bound.
have omega_pos := (@euclidean_unit_ball_volumeE R k).2.
have origin_support : measure_support mu (0 : X).
  apply: (measure_support_neighborhood_law (measure_support_specification mu) (0 : X)).2.
  move=> U U_open U_contains U_zero.
  have near_U : nbhs (0 : X) U by move: U_open; rewrite openE=> h; exact: h 0 U_contains.
  have /nbhs_ballP [e e_pos e_U] := near_U.
  pose rho := Num.min e 1 / 2.
  have rho_pos : 0 < rho by rewrite /rho divr_gt0 ?ltr0n // lt_min e_pos ltr01.
  have rho_lt_min : rho < Num.min e 1.
    have h : 0 < Num.min e 1 by rewrite lt_min e_pos ltr01.
    by rewrite /rho ltr_pdivrMr ?ltr0n //; lra.
  have min_le_e : Num.min e 1 <= e by rewrite ge_min lexx.
  have min_le_one : Num.min e 1 <= 1 by rewrite ge_min lexx orbT.
  have inside_U : @metric_closed_ball R X 0 rho `<=` U.
    move=> x hx; apply: e_U; rewrite ballEmdist.
    exact: le_lt_trans hx (lt_le_trans rho_lt_min min_le_e).
  have rho_lt_one := lt_le_trans rho_lt_min min_le_one.
  have mass_pos : 0 < delta * omega * rho^+k :=
    mulr_gt0 (mulr_gt0 delta_pos omega_pos) (exprn_gt0 k rho_pos).
  have bound := le_trans (lower_balls _ rho_pos rho_lt_one) (measure_mono measure_mu inside_U).
  by move: bound; rewrite U_zero lee_fin leNgt mass_pos.
have [q [positive_q mass_plane]] := plane_description origin_support.
pose A := [set x : X | L x = x /\ mdist z x < r /\ s*N x < N (L x)].
have inside_A : A `<=` K.
  move=> x [fixed_x [hx _]]; split; first exact: fixed_x.
  apply: le_lt_trans (metric_triangle (0 : X) z x) _.
  by apply: lt_le_trans _ ball_inside; rewrite ltrD2l.
have volume_A : H A = (omega * r^+k)%:E :=
  @menne_central_plane_cone_mass R k n T z r s positive_k fixed_z positive_r s_lt.
have cone_comparison := le_trans
  (@measure_mono R X mu measure_mu A _ (fun x hx => hx.2)) cone_bound.
rewrite (mass_plane A inside_A) volume_A -EFinM lee_fin -!mulrA in cone_comparison.
have volume_pos : 0 < omega * r^+k := mulr_gt0 omega_pos (exprn_gt0 k positive_r).
rewrite (ler_pM2r volume_pos) in cone_comparison.
have q_ge_one : 1 <= (q%:R : R) by rewrite ler1n.
have strictly_below_one : 1-delta < 1 by rewrite ltrBlDr ltrDl.
by move: (lt_le_trans (le_lt_trans cone_comparison strictly_below_one) q_ge_one); rewrite ltxx.
Qed.

End CentralPlaneConeContradiction.
