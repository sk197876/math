(** Menne (2010), Remark 3.10, p. 384.
    On a closed ball of radius at least λr and less than r, the
    mass of the surrounding open ball bounds the normalized mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import MetricClosedBalls CoveringFamilyUP MetricDensities
  EuclideanBallVolume MeasureUP MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [menne_3_10]: Menne (2010), Remark 3.10, p. 384.
    The ratio is at most M λ⁻ⁿ. Only monotonicity of the measure
    and comparison of the radii are used. *)
Theorem menne_3_10 (R : realType) (X : metricType R) (n : nat)
    (mu : set X -> \bar R) (a : X) (r rho M lambda : R) :
  is_measure mu -> 0 < r -> 0 < lambda -> lambda*r <= rho -> rho < r ->
  (mu (metric_open_ball a r) <= (M * euclidean_unit_ball_volume R n * r ^+ n)%:E)%E ->
  (metric_ball_density n mu a rho <= (M / lambda ^+ n)%:E)%E.
Proof.
move=> measure_mu r0 lambda0 lower_rho upper_rho mass_r.
pose omega := euclidean_unit_ball_volume R n.
have lambda_r0 : 0 < lambda*r := mulr_gt0 lambda0 r0.
have rho0 := lt_le_trans lambda_r0 lower_rho.
have mass_rho : (mu (metric_closed_ball a rho) <= (M * omega * r ^+ n)%:E)%E.
  apply: le_trans _ mass_r.
  apply: (@measure_mono R X mu measure_mu (metric_closed_ball a rho) (metric_open_ball a r))=> z hz.
  exact: le_lt_trans hz upper_rho.
have M0 : 0 <= M.
  have h := le_trans (measure_nonnegative measure_mu _) mass_r.
  have den0 := @metric_ball_density_denominator_positive R n r r0.
  by move: h; rewrite lee_fin -mulrA pmulr_lge0.
have lambda_pow0 : 0 < lambda ^+ n by exact: exprn_gt0.
have scale0 : 0 <= M / lambda ^+ n by rewrite divr_ge0 // ltW.
have powers : (lambda*r)^+n <= rho^+n.
  apply: lerXn2r lower_rho.
  - exact: ltW lambda_r0.
  - exact: ltW rho0.
have den0 := @metric_ball_density_denominator_positive R n rho rho0.
rewrite /metric_ball_density inver (gt_eqF den0) lee_pdivrMr //.
apply: le_trans mass_rho _.
rewrite -EFinM lee_fin -/omega.
have equal :
  M * omega * r ^+ n = (M / lambda ^+ n) * (omega * (lambda*r)^+n).
  by rewrite exprMn [omega * _]mulrCA !mulrA divfK ?gt_eqF.
rewrite equal.
have volume_bound : omega * (lambda*r)^+n <= omega * rho^+n :=
  ler_wpM2l (ltW (euclidean_unit_ball_volumeE R n).2) powers.
exact (ler_wpM2l scale0 volume_bound).
Qed.
