(** Allard (1972), proof of 5.4, p. 450. The variation
    ratio at a point of density at least d gives the
    exponential lower bound on ball mass by 5.1(3).
    Comparison balls around nearby such points give the
    same lower bound at a point of the weak limit. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype sequences
  lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanClosedBallCompact EuclideanBallVolume MetricClosedBalls CoveringFamilyUP
  MetricSubsetBackground MetricDensities MeasureUP MeasureBasic PartialFunctionUP
  RealExponentialUP RealExponentialSealed FlatExponentialPowerBound
  PositiveRadiusLowerApproximation.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalWeightRegularity AllardMonotonicityLemma
  AllardExtendedLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakDensityRadius.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation B := (@metric_closed_ball R X).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation weight V := (varifold_weight (@allard_local_to_ambient R n k U V)).
Local Notation variation V := (@allard_local_total_first_variation R n k U V).
Local Notation locally_bounded V :=
  (forall C : set X, compact C -> C `<=` U -> (variation V C < +oo)%E).

Lemma allard_5_4_ball_bound (V : set L -> \bar R) (y : X) (r p d : R) :
  open U -> allard_local_varifold V -> locally_bounded V ->
  0 < r -> B y r `<=` U -> 0 <= p -> (d%:E <= lower_metric_density k (weight V) y)%E ->
  (forall t, 0 < t -> t < r ->
    (variation V (B y t) <= p%:E * weight V (B y t))%E) ->
  ((alpha*d*r^+k/exp (p*r))%:E <= weight V (B y r))%E.
Proof.
move=> open_U is_V finite_V r0 inside p0 den small.
have [_ [c [density estimate]]] :=
  @allard_monotonicity_density R n k U V y r p open_U is_V finite_V r0 inside p0 small.
have [_ den_value] := (@metric_density_graph R X k (weight V) y c%:E).1 density.
have dc : d <= c by move: den; rewrite den_value lee_fin.
have alpha_pos := (euclidean_unit_ball_volumeE R k).2.
have pow0 : 0 < r^+k by rewrite exprn_gt0.
have exp0 := real_exponential_positive laws (p*r).
have lower := le_trans (ler_wpM2l (ltW alpha_pos) dc) (estimate r r0 (lexx r)).1.
pose m := fine (weight V (B y r)).
have algebra : (r^+k)^-1 * m * exp (p*r) = m * exp (p*r) / r^+k by ring.
have balance : alpha*d*r^+k <= fine (weight V (B y r))*exp (p*r).
  by rewrite -ler_pdivlMr // -/m -algebra.
have finite := allard_local_weight_compact_finite open_U is_V finite_V
  (@euclidean_closed_metric_ball_compact R n y r) inside.
have nonnegative := measure_nonnegative (allard_local_weight_is_measure is_V) (B y r).
have finite_mass : weight V (B y r) \is a fin_num by rewrite (ge0_fin_numE nonnegative).
by rewrite -(fineK finite_mass) lee_fin ler_pdivrMr.
Qed.

Theorem allard_5_4_density_from_close_points (V_ : nat -> set L -> \bar R)
    (mu : set X -> \bar R) (a : X) (D p d : R) :
  open U -> (forall i, allard_local_varifold (V_ i)) ->
  (forall i, locally_bounded (V_ i)) ->
  is_measure mu -> 0 < D -> 0 <= p -> 0 < d ->
  (mu (B a D) < +oo)%E ->
  (forall r, 0 < r < D -> (limn_esup (fun i => weight (V_ i) (B a r)) <= mu (B a r))%E) ->
  (forall N e, 0 < e -> exists i y, (N <= i)%N /\ mdist a y < e /\
      B y D `<=` U /\ (d%:E <= lower_metric_density k (weight (V_ i)) y)%E /\
      forall t, 0 < t -> t < D ->
        (variation (V_ i) (B y t) <= p%:E * weight (V_ i) (B y t))%E) ->
  (d%:E <= lower_metric_density k mu a)%E.
Proof.
move=> open_U is_V finite_V measure_mu D0 p0 d0 finite_D upper close.
have alpha_pos := (euclidean_unit_ball_volumeE R k).2.
have ball_bound r : 0 < r < D -> ((alpha*d*r^+k/exp (p*r))%:E <= mu (B a r))%E.
  move=> /andP [r0 rD].
  have exp_r0 := real_exponential_positive laws (p*r).
  pose c := alpha*d/exp (p*r).
  have c0 : 0 <= c by rewrite /c divr_ge0 ?mulr_ge0 ?ltW.
  have finite_r : mu (B a r) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_mu _)).
    apply: le_lt_trans _ finite_D; apply: (measure_mono measure_mu)=> x hx.
    exact: le_trans hx (ltW rD).
  have from_below s : 0 < s < r -> c*s^+k <= fine (mu (B a r)).
    move=> /andP [s0 sr].
    rewrite -lee_fin (fineK finite_r).
    rewrite leNgt; apply/negP=> smaller.
    have upper_r := upper r (ltac:(by rewrite r0 rD)).
    have [N _ hN] := limn_esup_lt (le_lt_trans upper_r smaller).
    have e0 : 0 < r-s by rewrite subr_gt0.
    have [i [y [Ni [near [inside [den small]]]]]] := close N (r-s) e0.
    have y_ball : B y s `<=` B a r.
      move=> x hx; apply: le_trans (metric_triangle a y x) _.
      have h := lerD (ltW near) hx.
      by move: h; rewrite subrK.
    have inside_s : B y s `<=` U.
      move=> x hx.
      exact: (inside x (le_trans hx (ltW (lt_trans sr rD)))).
    have bound_s := @allard_5_4_ball_bound (V_ i) y s p d open_U (is_V i)
      (finite_V i) s0 inside_s p0 den (fun t t0 ts => small t t0 (lt_trans ts (lt_trans sr rD))).
    have exp_s0 := real_exponential_positive laws (p*s).
    have exp_compare : exp (p*s) <= exp (p*r).
      rewrite leNgt (real_exponential_strict_order laws) -leNgt.
      nra.
    have coefficient : c*s^+k <= alpha*d*s^+k/exp (p*s).
      have -> : c*s^+k = (alpha*d*s^+k)*(exp (p*r))^-1 by rewrite /c; ring.
      apply: ler_wpM2l; first by rewrite !mulr_ge0 ?exprn_ge0 ?ltW.
      by rewrite (lef_pV2 exp_r0 exp_s0).
    have measure_i := allard_local_weight_is_measure (is_V i).
    have threshold : ((c*s^+k)%:E <= (alpha*d*s^+k/exp (p*s))%:E)%E by rewrite lee_fin.
    have lower_i := le_trans (le_trans threshold bound_s) (measure_mono measure_i y_ball).
    by move: (lt_le_trans (hN i Ni) lower_i); rewrite ltxx.
  have half0 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
  have half_r : r/2 < r by rewrite ltr_pdivrMr ?ltr0n // -[r in ltLHS]mulr1 ltr_pM2l ?ltr1n.
  have identity : alpha*d*r^+k/exp (p*r) = c*r^+k by rewrite /c; ring.
  rewrite identity -(fineK finite_r) lee_fin.
  apply: (@allard_power_left_limit R c (fine (mu (B a r))) (r/2) r k c0 half0 half_r)=> s hs sr.
  by apply: from_below; rewrite (lt_le_trans half0 hs) sr.
rewrite /lower_metric_density.
apply: positive_radius_lower_approximate_bound=> e e0.
pose delta := Num.min D (e/(d*(p+1))).
have product0 : 0 < d*(p+1) by rewrite mulr_gt0 // ltr_wpDl.
have delta0 : 0 < delta by rewrite /delta lt_min D0 divr_gt0.
exists delta; split=> // r /andP [r0 small].
have rD : r < D by move: small; rewrite /delta lt_min=> /andP [].
have small_product : d * p * r <= e.
  have right : r <= e/(d*(p+1)) by move: small; rewrite /delta lt_min=> /andP [_ /ltW].
  have upper_product := right; rewrite ler_pdivlMr // in upper_product.
  have dr0 : 0 <= d*r by rewrite mulr_ge0 ?ltW.
  nra.
have mass := ball_bound r (ltac:(by rewrite r0 rD)).
have denom := metric_ball_density_denominator_positive k r0.
have inv_denom : (0 <= ((alpha*r^+k)%:E)^-1)%E.
  by rewrite inver gt_eqF // lee_fin invr_ge0 (ltW denom).
have factor := lee_wpmul2r inv_denom mass.
rewrite /metric_ball_density.
apply: le_trans _ factor.
have rewrite_exp := @real_exponential_negative_inverse R (p*r).
rewrite inver gt_eqF // -EFinM lee_fin.
have quotient : (alpha*d*r^+k/exp (p*r))*(alpha*r^+k)^-1 = d*exp (- (p*r)).
  rewrite rewrite_exp.
  have -> : alpha*d*r^+k/exp (p*r)*(alpha*r^+k)^-1 =
      (alpha*r^+k)*(alpha*r^+k)^-1*(d*(exp (p*r))^-1) by ring.
  by rewrite mulfV ?gt_eqF // mul1r.
rewrite quotient.
have exp_lower := ler_wpM2l (ltW d0) (real_exponential_tangent laws (- (p*r))).
nra.
Qed.

End WeakDensityRadius.
