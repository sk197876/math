(** Isakov (1987), proof of Theorem 2, pp. 284–285. To bound
    two values of the top Whitney field, use the same nearest
    point if one endpoint is close to the jet set. Otherwise,
    the convex ball between the endpoints stays away from the
    jet set and the first differential of the field controls
    its oscillation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP Hom InnerNearestUP MetricClosedBalls InnerClosedBallConvex
  NormDifferentialUP NormDifferentialConvexBound InnerConvex RealPower RealPowerSuccessor.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolderWhitneyPairEstimate.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Variables (Z : lmodType R) (G : Z -> R).
Hypothesis hG : is_real_norm G.
Variables (A : set X) (xi : X -> X) (F : X -> Z) (alpha radius J C : R).
Hypothesis nearest : forall x, is_inner_nearest IP x A (xi x).
Local Notation dist x := (N (x-xi x)).
Local Notation power r := (real_power r alpha).
Local Notation gauge r := (real_power r (1-alpha)).

Theorem isakov_2_whitney_top_field_pair_bound (a : X) :
  A a -> 0 < alpha < 1 -> 0 < radius -> 0 <= J -> 0 <= C ->
  (forall b z, A b -> N (z-b) < radius -> G (F z-F b) <= J*power (N (z-b))) ->
  (forall z, 0 < dist z < radius -> exists L : Hom (R_n R m) Z,
    has_norm_differential N G (~` A) F z L /\ forall v, G (L v) <= C/gauge (dist z)*N v) ->
  forall x y, N (x-a) < radius/8 -> N (y-a) < radius/8 ->
    G (F x-F y) <= (2*J*power 3+C)*power (N (x-y)).
Proof.
move=> Aa /andP[alpha0 alpha1] radius0 J0 C0 boundary off x y close_x close_y.
have power0 r := real_power_nonnegative r alpha.
have constant0 : 0 <= 2*J*power 3+C := addr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 2) J0) (power0 3)) C0.
case: (eqVneq x y)=> [same|different].
- by rewrite same subrr (real_seminorm_zero hG.1) mulr_ge0.
pose d := N (x-y).
have d0 : 0 < d by rewrite /d inner_norm_gt0 subr_eq0.
have triangle z u v : N (z-v) <= N (z-u)+N (u-v).
  have -> : z-v=(z-u)+(u-v) by rewrite addrA subrK.
  exact: real_seminorm_triangle hN.1 _ _.
have d_bound : d < radius/4.
  have cap := triangle x a y.
  rewrite (real_seminorm_subtract hN.1 a y) in cap.
  apply: le_lt_trans cap _.
  have sum := ltrD close_x close_y.
  have -> : radius/4=radius/8+radius/8 by field.
  exact sum.
have d3 : 3*d < radius.
  have three0 : 0 < (3:R) by rewrite ltr0n.
  have three_bound : 3*d < 3*(radius/4) by rewrite ltr_pM2l.
  apply: lt_le_trans three_bound _.
  have -> : 3*(radius/4)=(3/4)*radius by ring.
  have div_le : (3:R)/4<=1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler_nat.
  have scaled := @ler_wpM2r R radius (ltW radius0) _ _ div_le.
  by rewrite mul1r in scaled.
case: (leP (dist x) (2*d))=> first.
- have xb : N (x-xi x)<=3*d.
    apply: le_trans first _.
    have scales : (2:R)<=3 by rewrite ler_nat.
    exact: (@ler_wpM2r R d (ltW d0) 2 3 scales).
  have yb : N (y-xi x)<=3*d.
    apply: le_trans (triangle y x (xi x)) _.
    rewrite (real_seminorm_subtract hN.1 y x) -/d.
    have -> : 3*d=d+2*d by ring.
    exact: lerD (lexx _) first.
  have bA := inner_nearest_member_law (nearest x).
  have hx := boundary (xi x) x bA (le_lt_trans xb d3).
  have hy := boundary (xi x) y bA (le_lt_trans yb d3).
  have split_value : F x-F y=(F x-F (xi x))+(F (xi x)-F y) by rewrite addrA subrK.
  rewrite split_value.
  apply: le_trans (real_seminorm_triangle hG.1 _ _) _.
  rewrite (real_seminorm_subtract hG.1 (F (xi x)) (F y)).
  apply: le_trans (lerD hx hy) _.
  have p_x := real_power_monotone (real_seminorm_nonnegative hN.1 (x-xi x)) xb alpha0.
  have p_y := real_power_monotone (real_seminorm_nonnegative hN.1 (y-xi x)) yb alpha0.
  apply: le_trans (lerD (ler_wpM2l J0 p_x) (ler_wpM2l J0 p_y)) _.
  rewrite (real_power_product _ (ler0n R 3) (ltW d0)).
  have -> : J*(power 3*power d)+J*(power 3*power d)=(2*J*power 3)*power d by ring.
  have right_nonnegative := mulr_ge0 C0 (power0 d).
  rewrite mulrDl.
  lra.
pose ball := metric_closed_ball x d.
have ball_convex : is_inner_convex ball := @inner_metric_closed_ball_convex R (R_n R m) (@euclidean_inner_product R m) IP x d.
have invert_exp : 0 < 1-alpha by rewrite subr_gt0.
have d_gauge_pos := real_power_strictly_positive (1-alpha) d0.
pose M := C/gauge d.
have M0 : 0 <= M := divr_ge0 C0 (ltW d_gauge_pos).
have derivative z : ball z -> exists L : Hom (R_n R m) Z,
    has_norm_differential N G (~` A) F z L /\ forall v, G (L v) <= M*N v.
  move=> xz.
  have xd : N (z-x)<=d.
    by move: xz; rewrite /ball /metric_closed_ball /mkset /= metric_sym inner_metric_distanceE.
  have d_dist : d < dist z.
    have nearest_x := inner_nearest_minimal_law (nearest x) (inner_nearest_member_law (nearest z)).
    have step := triangle x z (xi z).
    rewrite (real_seminorm_subtract hN.1 x z) in step.
    have bound := le_trans nearest_x (le_trans step (lerD xd (lexx _))).
    lra.
  have dist_radius : dist z < radius.
    have raw := inner_nearest_minimal_law (nearest z) Aa.
    apply: le_lt_trans (le_trans raw (triangle z x a)) _.
    apply: le_lt_trans (lerD xd (lexx _)) _.
    have small := ltrD d_bound close_x.
    apply: lt_le_trans small _.
    have -> : radius/4+radius/8 = (3/8)*radius by field.
    have scale : (3/8:R)<=1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler_nat.
    have scaled := @ler_wpM2r R radius (ltW radius0) _ _ scale.
    by rewrite mul1r in scaled.
  have dist0 := lt_trans d0 d_dist.
  have [L [actual bound]] := off z (andb_true_intro (conj dist0 dist_radius)).
  exists L; split; first exact actual.
  move=> v; apply: le_trans (bound v) _.
  apply: (@ler_wpM2r R (N v) (real_seminorm_nonnegative hN.1 v)).
  apply: (@ler_wpM2l R C C0).
  have gauge_dist_pos := real_power_strictly_positive (1-alpha) dist0.
  rewrite (lef_pV2 gauge_dist_pos d_gauge_pos).
  exact: (real_power_monotone (ltW d0) (ltW d_dist) invert_exp).
have xb : ball x by rewrite /ball /metric_closed_ball /mkset mdistxx ltW.
have yb : ball y by rewrite /ball /metric_closed_ball /mkset inner_metric_distanceE /d lexx.
have compare := @norm_differential_convex_bound R (R_n R m) Z N G hN hG (~` A) ball F M
  ball_convex M0 derivative x y xb yb.
have power_combine : d=gauge d*power d.
  by rewrite -real_power_add_exponents_positive // (subrK alpha 1) real_power_one_exponent ?ltW.
rewrite -/d /M [d in C/_*d]power_combine mulrA divfK ?gt_eqF // in compare.
apply: le_trans compare _; apply: (@ler_wpM2r R (power d) (power0 d)).
by rewrite lerDr !mulr_ge0 ?ler0n.
Qed.

End HolderWhitneyPairEstimate.
