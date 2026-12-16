(** Allard and Almgren (1976), proof of 3(2)--(4), p. 90.
    On an open region of stationarity, the weight density has
    the lower ball bound and upper semicontinuity of Allard
    (1972), 5.1(2). Integrality gives the lower bound one
    also at support points where the density need not be integer. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric CoveringFamilyUP
  MetricClosedBalls SubmanifoldCompactChartExistence MetricSubsetBackground EuclideanBallVolume
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureSupport MeasureSupportUP
  MetricDensities PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardLocalWeightRegularity AllardLocalIntegralDensity
  AllardMonotonicityLemma AllardMonotonicityDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section StationaryLocalDensity.
Variables (R : realType) (n : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation eta := (@allard_local_total_first_variation R n 1 U V).
Local Notation B a r := (@metric_open_ball R X a r).
Local Notation C a r := (@metric_closed_ball R X a r).

Theorem allard_almgren_3_local_density_lower_ball (a : X) :
  open U -> @allard_local_varifold R n 1 U V -> eta U=0%E -> U a ->
  exists c D : R, partial_function_graph (metric_density 1 mu) a c%:E /\ 0 < D /\
    forall r, 0 < r < D -> ((c*(2*r))%:E <= mu (B a r))%E.
Proof.
move=> open_U is_V stationary Ua.
have measure_mu := local_varifold_weight_is_measure is_V.
have [e e0 near_U] := (metricType_numDomainType.nbhs_mdistP a U).1
  (open_nbhs_nbhs (conj open_U Ua)).
pose D := e/2.
have D0 : 0 < D by rewrite /D divr_gt0 ?ltr0n.
have De : D < e by rewrite /D ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
have b_U : C a D `<=` U by move=> x near; exact: near_U x (le_lt_trans near De).
have [_ [c [actual lower]]] := @allard_5_1_2_monotonicity R n 1 U V a D open_U is_V stationary D0 b_U.
exists c,D; split; first exact actual.
split; first exact D0.
move=> r /andP[r0 rD].
have eta_m := allard_local_total_first_variation_is_measure is_V.
have eta_fin K : compact K -> K `<=` U -> (eta K < +oo)%E.
  move=> _ K_U; apply: le_lt_trans (measure_mono eta_m K_U) _.
  by rewrite stationary ltey.
have closed_finite t : t <= D -> mu (C a t) \is a fin_num.
  move=> tD; rewrite ge0_fin_numE; last exact: measure_nonnegative measure_mu _.
  apply: (@allard_local_weight_compact_finite R n 1 U V (C a t) open_U is_V eta_fin
    (@euclidean_inner_closed_ball_compact R n a t)).
  by move=> x near; exact: b_U x (le_trans near tD).
have finite : mu (B a r) \is a fin_num.
  rewrite ge0_fin_numE; last exact: measure_nonnegative measure_mu _.
  have inclusion : B a r `<=` C a r by move=> z near; exact: ltW near.
  have mass : (mu (C a r) < +oo)%E.
    by move: (closed_finite r (ltW rD)); rewrite ge0_fin_numE ?measure_nonnegative.
  exact: le_lt_trans (measure_mono measure_mu inclusion) mass.
case: (leP c 0)=> c0.
- apply: le_trans _ (measure_nonnegative measure_mu _).
  rewrite lee_fin; exact: mulr_le0_ge0 c0 (mulr_ge0 (ler0n R 2) (ltW r0)).
have two_c : 0 < 2*c by rewrite mulr_gt0 ?ltr0n.
have low (t : R) : 0 < t -> t < r -> ((c*(2*t))%:E <= mu (C a t))%E.
  move=> t0 tr; have tD := ltW (lt_trans tr rD).
  have estimate := lower t t0 tD.
  rewrite euclidean_unit_ball_volume1 expr1 in estimate.
  have scaled := ler_wpM2r (ltW t0) estimate.
  rewrite [(t^-1*fine (mu (C a t)))*t]mulrAC mulVf ?gt_eqF // mul1r in scaled.
  by rewrite -(fineK (closed_finite t tD)) lee_fin mulrA [c*2]mulrC.
rewrite -(fineK finite) lee_fin leNgt; apply/negP=> smaller.
pose mass := fine (mu (B a r)).
have mass0 : 0 <= mass := fine_ge0 (measure_nonnegative measure_mu _).
have below : mass/(2*c) < r.
  rewrite ltr_pdivrMr //.
  by have -> : r*(2*c)=c*(2*r) by ring.
pose t := (mass/(2*c)+r)/2.
have fraction0 : 0 <= mass/(2*c) := divr_ge0 mass0 (ltW two_c).
have t0 : 0 < t by rewrite /t divr_gt0 ?ltr0n //; lra.
have t_r : t < r by rewrite /t ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrD2r.
have t_mass : mass/(2*c) < t by rewrite /t ltr_pdivlMr ?ltr0n // mulr_natr mulr2n ltrD2l.
have inclusion : C a t `<=` B a r by move=> z near; exact: le_lt_trans near t_r.
have contradiction := le_trans (low t t0 t_r) (measure_mono measure_mu inclusion).
rewrite -(fineK finite) lee_fin -/mass in contradiction.
have less : mass < c*(2*t).
  move: t_mass; rewrite ltr_pdivrMr //.
  by have -> : t*(2*c)=c*(2*t) by ring.
by move: (lt_le_trans less contradiction); rewrite ltxx.

Qed.

Theorem allard_almgren_3_local_density_at_least_one_on_support (a : X) (c : R) :
  open U -> @is_local_integral_varifold R n 1 U V -> eta U=0%E ->
  U a -> measure_support mu a -> partial_function_graph (metric_density 1 mu) a c%:E ->
  1 <= c.
Proof.
move=> open_U integral_V stationary Ua supported at_c.
have is_V := integral_V.1.
have measure_mu := local_varifold_weight_is_measure is_V.
rewrite leNgt; apply/negP=> c1.
have [d d0 upper] := @allard_5_1_2_upper_semicontinuous R n 1 U V a c 1 open_U is_V stationary Ua at_c c1.
have ae := @allard_local_3_5_1_c R n 1 U V open_U integral_V.
have null : mu (B a d)=0%E.
  apply: (measure_null_subset measure_mu _ ae)=> x near.
  move=> [q [q0 at_q]].
  have [_ [c' at_c' c'1]] := upper x near.
  have same : c' = q%:R := EFin_inj (partial_function_single_valued at_c' at_q).
  have q1 : (1:R) <= q%:R by rewrite ler1n.
  by move: c'1; rewrite same ltNge q1.
have a_B : B a d a by rewrite /metric_open_ball /mkset mdistxx.
exact: ((measure_support_neighborhood_law (measure_support_specification mu) a).1 supported
  (B a d) (metric_open_ball_open a d) a_B null).
Qed.

End StationaryLocalDensity.
