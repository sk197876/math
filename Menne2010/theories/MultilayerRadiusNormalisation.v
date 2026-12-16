(** Menne (2010), proof of Lemma 3.11, p. 384.
    Reduce the outer radius to the sum of the offset and
    target radii, with at most double the mass coefficient.
    The normalised target radius is bounded away from zero. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals ereal topology lra ring.
From Federer Require Import MetricClosedBalls CoveringFamilyUP MetricDensities
  EuclideanBallVolume MeasureUP MeasureBasic.
From Menne2010 Require Import QuasiMonotonicityRadiusBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerRadiusNormalisation.
Variables (R : realType) (X : metricType R) (n : nat).
Variable mu : set X -> \bar R.
Variable x : X.
Local Notation B r := (@metric_open_ball R X x r).
Local Notation K r := (@metric_closed_ball R X x r).
Local Notation omega := (euclidean_unit_ball_volume R n).

Theorem menne_3_11_reduced_outer_radius_mass (M N lambda r d t : R) :
  is_measure mu -> 0 <= M <= N -> N <= 2*M -> 0 < lambda < 1 -> 1/2 <= lambda^+n ->
  0 <= d -> 0 < t -> d+t <= r ->
  (mu (B r) <= (M*omega*r^+n)%:E)%E ->
  (forall rho, 0 < rho <= lambda*r -> (mu (K rho) <= (N*omega*rho^+n)%:E)%E) ->
  (mu (B (d+t)) <= (2*M*omega*(d+t)^+n)%:E)%E.
Proof.
move=> measure_mu /andP[M0 MN] cap_N /andP[lambda0 lambda1] power_lower d0 t0 dr mass small.
set rho := d+t.
have rho0 : 0 < rho by rewrite /rho; lra.
have r0 := lt_le_trans rho0 dr.
have open_closed a : B a `<=` K a by move=> y near; exact: ltW near.
have constant0 a : 0 <= a -> 0 <= omega*a^+n.
  by move=> a0; exact: mulr_ge0 (ltW (euclidean_unit_ball_volumeE R n).2) (exprn_ge0 _ a0).
have enlarge_constant a b r' : a <= b -> 0 <= r' -> (a*omega*r'^+n <= b*omega*r'^+n).
  by move=> ab radius; rewrite -!mulrA; exact: (@ler_wpM2r R _ (constant0 _ radius) _ _ ab).
case: (ltP rho r)=> [lt_r|ge_r]; last first.
  have -> : rho = r by apply/le_anti/andP; split.
  apply: le_trans mass _; rewrite lee_fin; apply: enlarge_constant (ltW r0).
  exact: le_trans MN cap_N.
case: (leP rho (lambda*r))=> [at_most|greater].
- have inside := @measure_mono R X mu measure_mu (B rho) (K rho) (open_closed rho).
  apply: le_trans inside (le_trans (small _ (andb_true_intro (conj rho0 at_most))) _).
  rewrite lee_fin; exact: enlarge_constant _ _ _ cap_N (ltW rho0).
- have ratio := @menne_3_10 R X n mu x r rho M lambda measure_mu r0 lambda0 (ltW greater) lt_r mass.
  have denom := @metric_ball_density_denominator_positive R n rho rho0.
  have big_case : (mu (K rho) <= (M/lambda^+n*(omega*rho^+n))%:E)%E.
    by move: ratio; rewrite /metric_ball_density inver (gt_eqF denom) lee_pdivrMr // -EFinM.
  have fraction : M/lambda^+n <= 2*M.
    rewrite ler_pdivrMr ?exprn_gt0 //.
    have comparison := @ler_wpM2l R M M0 _ _ power_lower.
    have scaled := @ler_wpM2l R 2 (ler0n R _) _ _ comparison.
    have half_cancel : (2:R)*(M*(1/2)) = M.
      have half : (2:R)*(1/2) = 1 by rewrite mul1r mulfV ?gt_eqF ?ltr0n.
      by rewrite mulrCA half mulr1.
    by move: scaled; rewrite half_cancel mulrA.
  apply: le_trans (@measure_mono R X mu measure_mu (B rho) (K rho) (open_closed rho)) _.
  apply: le_trans big_case _; rewrite lee_fin -[in leRHS]mulrA.
  exact: (@ler_wpM2r R _ (constant0 _ (ltW rho0)) _ _ fraction).
Qed.

Lemma menne_3_11_positive_target_radius (M d t : R) :
  0 <= M -> 0 <= d -> 0 < t -> d+t = 1 -> d <= M*t ->
  1/(M+1) <= t.
Proof.
move=> M0 d0 t0 sum bound.
have denom : 0 < M+1 by apply: lt_le_trans ltr01 _; rewrite lerDr.
rewrite ler_pdivrMr // mulrC mulrDl mul1r.
lra.
Qed.

End MultilayerRadiusNormalisation.
