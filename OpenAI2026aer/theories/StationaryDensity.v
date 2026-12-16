(** OpenAI (2026), Lemma 2.1, the density and ball-mass estimates.
    The local monotonicity theorem of Allard applies directly to a varifold
    on the Grassmann bundle over the open set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureAlmostPositiveWitness MeasureSupportUP MeasureSupport
  MetricDensities PartialFunctionUP EuclideanBallVolume RealExponentialUP RealExponentialSealed.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalFirstVariation AllardLocalIntegralDensity
  AllardMonotonicityLemma AllardMonotonicityDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryDensity.
Variables (R : realType) (n m : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation G := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable U : set X.
Variable V : set (@metric_subset R G (pi @^-1` U)) -> \bar R.
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation alpha := (euclidean_unit_ball_volume R m).
Local Notation B := (@metric_open_ball R X).
Local Notation C := (@metric_closed_ball R X).

Hypotheses (open_U : open U) (integral_V : is_local_integral_varifold V)
  (stationary : variation U = 0%E).

(** Source for [aer_2_1_density_closed_balls]: OpenAI (2026), Lemma 2.1,
    blueprint lt:monotonicity(1). *)
Lemma aer_2_1_density_closed_balls (x : X) (r : R) :
  0 < r -> C x r `<=` U ->
  exists c : R, [ /\ partial_function_graph (metric_density m weight) x c%:E,
    (forall s t, 0 < s -> s <= t -> t <= r ->
      (s^+m)^-1 * fine (weight (C x s)) <=
      (t^+m)^-1 * fine (weight (C x t))) &
    forall s, 0 < s -> s <= r ->
      ((alpha * c * s^+m)%:E <= weight (C x s))%E ].
Proof.
move=> r0 inside.
have is_V := integral_V.1.
have variation_zero := allard_stationary_local_zero is_V stationary.
have finite_variation (K : set X) :
    compact K -> K `<=` U -> (variation K < +oo)%E.
  by move=> _ K_U; rewrite variation_zero // ltey.
have smaller t : t <= r -> C x t `<=` U.
  by move=> tr y hy; apply: inside; exact: le_trans hy tr.
have bound t : 0 < t -> t < r ->
    (variation (C x t) <= (0 : R)%:E * weight (C x t))%E.
  by move=> _ tr; rewrite variation_zero ?mul0e //; exact: smaller (ltW tr).
have [_ [c [density lower]]] :=
  allard_monotonicity_density open_U is_V finite_variation r0 inside (lexx 0) bound.
have [d [_ monotone _]] := allard_5_1_2 open_U is_V stationary r0 inside.
exists c; split=> //.
  move=> s t s0 st tr; exact (monotone s t s0 st (smaller t tr)).
move=> s s0 sr.
have [low _] := lower s s0 sr.
rewrite mul0r (real_exponential_zero (@RealExponential.laws R)) mulr1 in low.
have s_power0 : 0 < s^+m := exprn_gt0 m s0.
move: low; rewrite [leRHS]mulrC ler_pdivlMr // => low.
have measure_weight := local_varifold_weight_is_measure is_V.
have compact_s := @euclidean_closed_metric_ball_compact R n x s.
have finite_s := allard_local_weight_compact_finite open_U is_V finite_variation
  compact_s (smaller s sr).
have fin_s : weight (C x s) \is a fin_num.
  by rewrite ge0_fin_numE //; exact: measure_nonnegative measure_weight _.
by rewrite -(fineK fin_s) lee_fin.
Qed.

(** Source for [aer_2_1_support_density]: OpenAI (2026), Lemma 2.1,
    blueprint lt:monotonicity(2), the lower bound for the density. *)
Lemma aer_2_1_support_density (x : X) (c : R) :
  U x -> measure_support weight x ->
  partial_function_graph (metric_density m weight) x c%:E -> 1 <= c.
Proof.
move=> in_U support_x density.
rewrite leNgt; apply/negP=> c_lt.
have is_V := integral_V.1.
have [d d0 low] := allard_5_1_2_upper_semicontinuous open_U is_V stationary
  in_U density c_lt.
have ae := allard_local_3_5_1_c open_U integral_V.
have measure_weight := local_varifold_weight_is_measure is_V.
have in_ball : B x d x by rewrite /metric_open_ball /= mdistxx.
have nonzero := (measure_support_neighborhood_law
  (measure_support_specification weight) x).1 support_x (B x d)
  (metric_open_ball_open x d) in_ball.
have [y [y_ball [q [q0 density_q]]]] :=
  @measure_almost_positive_set_witness R X weight measure_weight (B x d) _ nonzero ae.
have [_ [e density_e e_lt]] := low y y_ball.
have eq_q := EFin_inj (partial_function_single_valued density_e density_q).
have eq_lt : (q%:R : R) < 1 by rewrite -eq_q.
have q_ge : (1 : R) <= q%:R by rewrite ler1n.
by move: eq_lt; rewrite ltNge q_ge.
Qed.

(** Source for [aer_2_1_open_ball_mass]: OpenAI (2026), Lemma 2.1,
    blueprint lt:monotonicity(2), the lower bound for the open-ball mass. *)
Lemma aer_2_1_open_ball_mass (x : X) (r : R) :
  measure_support weight x -> 0 < r -> C x r `<=` U ->
  ((alpha * r^+m)%:E <= weight (B x r))%E.
Proof.
move=> support_x r0 inside.
have in_U : U x by apply: inside; rewrite /metric_closed_ball /= mdistxx ltW.
have [c [density _ lower]] := aer_2_1_density_closed_balls r0 inside.
have c1 := aer_2_1_support_density in_U support_x density.
have alpha0 := (euclidean_unit_ball_volumeE R m).2.
have is_V := integral_V.1.
have measure_weight := local_varifold_weight_is_measure is_V.
have ssub : B x r `<=` C x r by move=> y; exact: ltW.
have variation_zero := allard_stationary_local_zero is_V stationary.
have finite_variation (K : set X) :
    compact K -> K `<=` U -> (variation K < +oo)%E.
  by move=> _ K_U; rewrite variation_zero // ltey.
have fin_open : weight (B x r) \is a fin_num.
  rewrite ge0_fin_numE ?(measure_nonnegative measure_weight) //.
  have mono := @measure_mono R X weight measure_weight (B x r) (C x r) ssub.
  have finite_closed := allard_local_weight_compact_finite open_U is_V finite_variation
    (@euclidean_closed_metric_ball_compact R n x r) inside.
  exact: le_lt_trans mono finite_closed.
rewrite -(fineK fin_open) lee_fin.
have half0 : 0 < r / 2 by rewrite divr_gt0.
have half_lt : r / 2 < r by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
apply: (@allard_power_left_limit R alpha _ (r / 2) r m (ltW alpha0)
  half0 half_lt)=> s half_s sr.
have s0 := lt_le_trans half0 half_s.
have mass := lower s s0 (ltW sr).
have into_open : C x s `<=` B x r by move=> y ys; exact: le_lt_trans ys sr.
have mono := @measure_mono R X weight measure_weight (C x s) (B x r) into_open.
have := le_trans mass mono.
rewrite -(fineK fin_open) lee_fin=> bound.
apply: le_trans _ bound.
have alpha_le := ler_wpM2l (ltW alpha0) c1.
rewrite mulr1 in alpha_le.
have s_power0 : 0 <= s^+m by rewrite exprn_ge0 //; exact: ltW s0.
exact (ler_wpM2r s_power0 alpha_le).
Qed.
End StationaryDensity.
