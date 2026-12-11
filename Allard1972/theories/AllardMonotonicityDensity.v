(** Allard (1972), 5.1(2), pp. 445–446, as corollary al:5.1(2) of the
    Allard blueprint (sections2to5.tex), for a stationary varifold V in an
    open set U of R^n: Theta^k(||V||, a) exists, t^(-k) ||V|| B(a,t) is
    nondecreasing on 0 < t < dist(a, R^n ~ U),
      r^(-k) ||V|| B(a,r) - Theta^k(||V||, a) alpha(k)
        = int_{B(a,r) x G(n,k)} |x-a|^(-k-2) |S_perp(x-a)|^2 dV(x,S),
    with integrand 0 for x = a, and Theta^k(||V||, .) is upper
    semicontinuous on U. Since delta V = 0, the proof of 5.1(1) with
    f(t) = t^(-k-1) gives the identity for 0 < r < s
    ([allard_radial_stationary_identity_at_origin]); it is translated to
    the centre a and localised to U as in [AllardMonotonicityFormula].
    Lebesgue's increasing convergence theorem (Federer 2.4.7) along
    r_j = r/(j+2) gives the formula.

    Divergences. Stationarity is written ||delta V|| U = 0, as in 4.2. The
    condition 0 < r < dist(a, R^n ~ U) is written B(a,r) ⊆ U, which is
    equivalent for open U; accordingly the interval of monotonicity is
    {t : 0 < t, B(a,t) ⊆ U}. The integral over B(a,r) x G(n,k) is the
    integral with respect to V of the integrand which vanishes off
    {(x,S) : 0 < |x-a| <= r}. Upper semicontinuity is stated at each x in U:
    if Theta^k(||V||, x) < b, then Theta^k(||V||, y) exists and is less
    than b for y near x. Its proof uses
    Theta^k(||V||, y) alpha(k) <= s^(-k) ||V|| B(y,s) <= s^(-k) ||V|| B(x,t)
    for |y-x| < t-s, with s < t close to t; the blueprint phrases this as
    an infimum of upper semicontinuous functions of x. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerProductUP Hom TensorUP MetricClosedBalls MetricSubsetBackground EuclideanClosedBallCompact
  RealMetricBackground EuclideanBallVolume MetricDensities PositiveRadiusLimits
  PositiveRadiusFiniteApproximation PositiveRadiusLimitBounds MeasureUP MeasureBasic
  MeasurePushforward MeasureRestriction RadonBorelRegularity MeasureSupportUP MeasureSupport
  RadonMeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence PartialFunctionUP
  SummableRealFunctionUP ExtendedRealOrderLimit RealErrorOrderLimit RealIncreasingIntegralLimit
  RealExponentialUP RealExponentialSealed MeasureAlmostUP MeasureAlmostBasic
  MeasureConullZeroIntegral MeasureIntegralComparison.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardLocalVarifolds AllardLocalFirstVariation AllardRadialLocalVarifold
  AllardLocalIntegralAgreement AllardRadialCumulativeMeasures AllardRadialMonotonicity
  AllardRadialTranslation AllardMonotonicityIdentity AllardMonotonicityFormula
  AllardMonotonicityLemma.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardMonotonicityDensity.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation cb := (@metric_closed_ball R X).
Local Notation idE := (hom_of_linear (linear_id E)).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation exp := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [allard_5_1_2_annulus]: Allard 5.1(2), p. 445, and the
    proof of 5.1(1), p. 445, with E = 1: the integrand
    |x-a|^(-k-2) |S_perp(x-a)|^2 on {(x,S) : r < |x-a| <= s}, and 0
    elsewhere. For r = 0 it is the integrand of 5.1(2) on B(a,s) x G(n,k),
    which is 0 for x = a. Definition. *)
Definition allard_5_1_2_annulus (a : X) (r s : R) (z : GB) : R :=
  if (r < mdist a z.1) && (mdist a z.1 <= s)
  then ((mdist a z.1)^+k.+2)^-1 * N ((idE - (set_val z.2 : Hom E E)) (z.1 - a : E))^+2
  else 0.

(** Source for [allard_5_1_2_annulus_ge0]: Allard 5.1(2), p. 445: the
    integrand is nonnegative. Supporting result. *)
Lemma allard_5_1_2_annulus_ge0 (a : X) (r s : R) (z : GB) : 0 <= allard_5_1_2_annulus a r s z.
Proof.
rewrite /allard_5_1_2_annulus; case: ifP=> // _.
by rewrite mulr_ge0 ?sqr_ge0 ?invr_ge0 ?exprn_ge0 ?mdist_ge0.
Qed.

(** Source for [allard_5_1_2_identity_euclidean]: proof of Allard 5.1(2),
    p. 446, for V in V_k(R^n) with ||delta V|| a Radon measure on R^n and
    ||delta V|| B(a,s) = 0: for 0 < r < s,
      s^(-k) ||V|| B(a,s) - r^(-k) ||V|| B(a,r)
        = int_{r < |x-a| <= s} |x-a|^(-k-2) |S_perp(x-a)|^2 dV(x,S).
    Proof step. *)
Theorem allard_5_1_2_identity_euclidean (V : set GB -> \bar R) (a : X) (r s : R) :
  is_varifold V -> is_radon_measure (total_first_variation V) -> 0 < r -> r < s ->
  total_first_variation V (cb a s) = 0%E ->
  exists c : R, is_measure_integral V (real_total_integrand (allard_5_1_2_annulus a r s)) c%:E /\
    (s^+k)^-1 * fine (varifold_weight V (cb a s)) -
    (r^+k)^-1 * fine (varifold_weight V (cb a r)) = c.
Proof.
move=> is_V radon_variation r0 rs stationary.
have is_W := allard_centred_varifold_is_varifold a is_V.
have radon_W := allard_centred_total_variation_radon a is_V radon_variation.
have stationary_W : total_first_variation (allard_centred_varifold a V) (cb 0 s) = 0%E.
  by rewrite (allard_centred_total_variation a is_V) /measure_pushforward allard_shift_ball.
have [c [integral balance]] :=
  allard_radial_stationary_identity_at_origin is_W radon_W r0 rs stationary_W.
exists c; split; last by rewrite -balance !allard_centred_ball_weight.
have h := (allard_centred_varifold_integral a _ _ is_V).1 integral.
apply: (measure_integral_graph_equivalent _ h)=> z v.
rewrite !real_total_integrand_graph /allard_5_1_2_annulus.
have radius_z : @allard_bundle_radius R n k (allard_bundle_shift a z) = mdist a z.1.
  by rewrite -allard_shift_distance inner_metric_distanceE sub0r inner_normN.
by rewrite radius_z.
Qed.

(** Source for [allard_real_integral_ge0]: Federer 2.4.2, p. 81: the
    integral of a nonnegative function is nonnegative. Supporting
    result. *)
Lemma allard_real_integral_ge0 (T : choiceType) (rho : set T -> \bar R) (f : T -> R) (c : R) :
  is_measure rho -> (forall z, 0 <= f z) -> is_measure_integral rho (real_total_integrand f) c%:E ->
  0 <= c.
Proof.
move=> measure_rho f_ge0 integral.
have zero : is_measure_integral rho (real_total_integrand (fun _ : T => 0 : R)) 0%E.
  apply: (measure_almost_zero_integral measure_rho).
  apply: (measure_almost_everywhere_mono measure_rho _
    (measure_almost_everywhere_true measure_rho))=> z _.
  by apply/real_total_integrand_graph.
rewrite -lee_fin; apply: (measure_integral_monotone measure_rho zero integral).
apply: (measure_almost_everywhere_mono measure_rho _
  (measure_almost_everywhere_true measure_rho))=> z _.
exists 0%E, (f z)%:E; split; first exact/real_total_integrand_graph.
by split; [exact/real_total_integrand_graph | rewrite lee_fin].
Qed.

(** Source for [allard_ball_density_finite]: Federer 2.10.19, p. 181: if
    mu B(x,t) is finite, the quotient alpha(k)^(-1) t^(-k) mu B(x,t) is
    the real number mu B(x,t) / (alpha(k) t^k). Supporting result. *)
Lemma allard_ball_density_finite (rho : set X -> \bar R) (x : X) (t : R) :
  0 < t -> rho (cb x t) \is a fin_num ->
  metric_ball_density k rho x t = (fine (rho (cb x t)) / (alpha * t^+k))%:E.
Proof.
move=> t0; rewrite /metric_ball_density; case: (rho (cb x t))=> [m _| |] //=.
by rewrite inver gt_eqF ?metric_ball_density_denominator_positive // -EFinM.
Qed.

(** Source for [allard_radius_sequence_small]: proof of Allard 5.1(2),
    p. 446: the radii r/(j+2) tend to 0. Supporting result. *)
Lemma allard_radius_sequence_small (r d : R) :
  0 <= r -> 0 < d -> exists N : nat, forall j, (N <= j)%N -> r / j.+2%:R < d.
Proof.
move=> r0 d0; have rd0 : 0 <= r / d by rewrite divr_ge0 // ltW.
exists (Num.bound (r / d))=> j Nj.
have lt_N := archi_boundP rd0.
have N_j : (Num.bound (r / d))%:R <= j%:R :> R by rewrite ler_nat.
have j_lt : j%:R < j.+2%:R :> R by rewrite ltr_nat.
have rd_lt := lt_trans (lt_le_trans lt_N N_j) j_lt.
have j2 : 0 < j.+2%:R :> R by rewrite ltr0n.
by rewrite ltr_pdivrMr // mulrC -ltr_pdivrMr.
Qed.

Section Domain.
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation variation := (@allard_local_total_first_variation R n k U V).
Local Notation mu := (varifold_weight ambient).

(** Source for [allard_stationary_local_zero]: Allard 4.2, p. 435: if V is
    stationary in U, then ||delta V|| A = 0 for A ⊆ U. Supporting
    result. *)
Lemma allard_stationary_local_zero (A : set X) :
  @allard_local_varifold R n k U V -> variation U = 0%E -> A `<=` U -> variation A = 0%E.
Proof.
move=> is_V stationary A_U.
have measure_variation := allard_local_total_first_variation_is_measure is_V.
apply/eqP; rewrite eq_le measure_nonnegative // andbT -stationary.
exact: measure_mono measure_variation _ _ A_U.
Qed.

(** Source for [allard_5_1_2_identity]: proof of Allard 5.1(2), p. 446:
    if V in V_k(U) is stationary, 0 < r < s and B(a,s) ⊆ U, then
      s^(-k) ||V|| B(a,s) - r^(-k) ||V|| B(a,r)
        = int_{r < |x-a| <= s} |x-a|^(-k-2) |S_perp(x-a)|^2 dV(x,S),
    also when ||V|| B(a,r) = 0. Proof step. *)
Theorem allard_5_1_2_identity (a : X) (r s : R) :
  open U -> @allard_local_varifold R n k U V -> variation U = 0%E ->
  0 < r -> r < s -> cb a s `<=` U ->
  exists c : R,
    is_measure_integral ambient (real_total_integrand (allard_5_1_2_annulus a r s)) c%:E /\
    (s^+k)^-1 * fine (mu (cb a s)) - (r^+k)^-1 * fine (mu (cb a r)) = c.
Proof.
move=> open_U is_V stationary r0 rs cb_U.
have zero := allard_stationary_local_zero is_V stationary.
have finite_local (C : set X) : compact C -> C `<=` U -> (variation C < +oo)%E.
  by move=> _ C_U; rewrite zero // ltey.
have compact_cb := @euclidean_closed_metric_ball_compact R n a s.
have [W [H [is_W radon_delta [open_H [cb_H H_U]] same_W [same_weight same_delta]]]] :=
  @allard_radial_local_varifold R n k U V (cb a s) is_V open_U compact_cb cb_U finite_local.
have stationary_W : total_first_variation W (cb a s) = 0%E.
  by rewrite (same_delta _ cb_H) zero.
have [c [integral balance]] :=
  allard_5_1_2_identity_euclidean is_W radon_delta r0 rs stationary_W.
have cb_mono t : t <= s -> cb a t `<=` cb a s.
  by move=> ts y hy; exact: le_trans hy ts.
have massE t : t <= s -> varifold_weight W (cb a t) = mu (cb a t).
  by move=> ts; rewrite (same_weight (cb a t) (subset_trans (cb_mono t ts) cb_H)).
have open_piH : open (pi @^-1` H).
  by move/continuousP: (@grassmann_bundle_point_continuous R n k); apply.
exists c; split; last by rewrite -balance !massE ?(ltW rs).
apply: (allard_local_integral_agreement (varifold_measure is_W) _
  (radon_open_measurable (varifold_radon is_W) open_piH)
  (allard_ambient_open_measurable is_V open_piH) same_W _ c%:E).1 integral.
- exact: measure_pushforward_is_measure is_V.1.
- move=> z outside; rewrite /allard_5_1_2_annulus; case: ifP=> // /andP [_ zs].
  by exfalso; apply: outside; exact: cb_H _ zs.
Qed.

(** Source for [allard_5_1_2]: Allard 5.1(2), p. 445, with the blueprint
    corollary al:5.1(2): suppose V in V_k(U) is stationary, a in U and
    0 < r < dist(a, R^n ~ U). Then Theta^k(||V||, a) exists,
    t^(-k) ||V|| B(a,t) is nondecreasing on 0 < t < dist(a, R^n ~ U), and
      r^(-k) ||V|| B(a,r) - Theta^k(||V||, a) alpha(k)
        = int_{B(a,r) x G(n,k)} |x-a|^(-k-2) |S_perp(x-a)|^2 dV(x,S),
    the integrand being 0 for x = a. Direct formalisation, with the
    divergences of the module header. *)
Theorem allard_5_1_2 (a : X) (r : R) :
  open U -> @allard_local_varifold R n k U V -> variation U = 0%E ->
  0 < r -> cb a r `<=` U ->
  exists c : R, [/\ partial_function_graph (metric_density k mu) a c%:E,
    (forall t s, 0 < t -> t <= s -> cb a s `<=` U ->
      (t^+k)^-1 * fine (mu (cb a t)) <= (s^+k)^-1 * fine (mu (cb a s))) &
    is_measure_integral ambient (real_total_integrand (allard_5_1_2_annulus a 0 r))
      ((r^+k)^-1 * fine (mu (cb a r)) - c * alpha)%:E].
Proof.
move=> open_U is_V stationary r0 cb_U.
have zero := allard_stationary_local_zero is_V stationary.
have finite_local (C : set X) : compact C -> C `<=` U -> (variation C < +oo)%E.
  by move=> _ C_U; rewrite zero // ltey.
have measure_ambient : is_measure ambient := measure_pushforward_is_measure set_val is_V.1.
have measure_mu := measure_pushforward_is_measure pi measure_ambient.
have mu_ge0 (A : set X) : (0 <= mu A)%E := measure_nonnegative measure_mu _.
have bound t : 0 < t -> t < r -> (variation (cb a t) <= 0%:E * mu (cb a t))%E.
  move=> _ t_lt; rewrite mul0e zero //.
  by move=> z hz; apply: cb_U; exact: le_trans hz (ltW t_lt).
have [_ [c [density bounds]]] :=
  allard_monotonicity_density open_U is_V finite_local r0 cb_U (lexx 0) bound.
have expE (t : R) : exp (0 * t) = 1 by rewrite mul0r (real_exponential_zero laws).
have lower t : 0 < t -> t <= r -> alpha * c <= (t^+k)^-1 * fine (mu (cb a t)).
  by move=> t0 tr; have [low _] := bounds t t0 tr; rewrite expE mulr1 in low.
have finite t : t <= r -> mu (cb a t) \is a fin_num.
  move=> tr; rewrite ge0_fin_numE ?mu_ge0 //.
  apply: (allard_local_weight_compact_finite open_U is_V finite_local
    (@euclidean_closed_metric_ball_compact R n a t)).
  by move=> z hz; apply: cb_U; exact: le_trans hz tr.
exists c; split=> //.
  move=> t s t0 ts cb_s.
  have [->|t_ne] := eqVneq t s; first exact: lexx.
  have t_lt : t < s by rewrite lt_neqAle t_ne ts.
  have [c' [integral balance]] := allard_5_1_2_identity open_U is_V stationary t0 t_lt cb_s.
  have c'0 := allard_real_integral_ge0 measure_ambient (@allard_5_1_2_annulus_ge0 a t s) integral.
  by rewrite -subr_ge0 balance.
pose rj (j : nat) := r / j.+2%:R.
have rj0 j : 0 < rj j by rewrite /rj divr_gt0 // ltr0n.
have rj_lt j : rj j < r.
  by rewrite /rj ltr_pdivrMr ?ltr0n // ltr_pMr // ltr1n.
have rj_mono i j : (i <= j)%N -> rj j <= rj i.
  move=> ij; rewrite /rj ler_pdivrMr ?ltr0n // mulrAC ler_pdivlMr ?ltr0n //.
  by rewrite ler_wpM2l ?(ltW r0) // ler_nat ltnS ltnS.
pose f (j : nat) := allard_5_1_2_annulus a (rj j) r.
pose q (j : nat) := (rj j ^+ k)^-1 * fine (mu (cb a (rj j))).
pose L := (r^+k)^-1 * fine (mu (cb a r)) - c * alpha.
have integral_f j : is_measure_integral ambient (real_total_integrand (f j))
    ((r^+k)^-1 * fine (mu (cb a r)) - q j)%:E.
  have [c' [integral balance]] :=
    allard_5_1_2_identity open_U is_V stationary (rj0 j) (rj_lt j) cb_U.
  by rewrite /q balance.
have f_ge0 j z : 0 <= f j z := @allard_5_1_2_annulus_ge0 a (rj j) r z.
have f_mono j z : f j z <= f j.+1 z.
  rewrite /f /allard_5_1_2_annulus; case: ifP=> [/andP [lo hi]|_].
    have lo' : rj j.+1 < mdist a z.1 := le_lt_trans (rj_mono _ _ (leqnSn j)) lo.
    by rewrite lo' hi.
  exact: allard_5_1_2_annulus_ge0.
have f_limit z : extended_order_limit (fun j => (f j z)%:E)
    (allard_5_1_2_annulus a 0 r z)%:E.
  apply: real_error_extended_order_limit=> e e0.
  rewrite /f /allard_5_1_2_annulus.
  have [/andP [lo hi]|outside] := boolP ((0 < mdist a z.1) && (mdist a z.1 <= r)).
    have [N small] := allard_radius_sequence_small (ltW r0) lo.
    by exists N=> j Nj; rewrite (small j Nj) hi /= subrr normr0.
  exists 0%N=> j _.
  case: ifP=> [/andP [lo hi]|_]; last by rewrite subrr normr0.
  by move: outside; rewrite hi (lt_trans (rj0 j) lo).
have q_limit : extended_order_limit
    (fun j => ((r^+k)^-1 * fine (mu (cb a r)) - q j)%:E) L%:E.
  apply: real_error_extended_order_limit=> e e0.
  have alpha0 : 0 < alpha := (euclidean_unit_ball_volumeE R k).2.
  have upper : (positive_radius_upper_limit (metric_ball_density k mu a) <= c%:E)%E.
    by change (upper_metric_density k mu a <= c%:E)%E; rewrite density.1.
  have e20 : 0 < e / 2 / alpha by rewrite !divr_gt0.
  have [d [d0 close]] := positive_radius_upper_finite_approximation upper e20.
  have [N small] := allard_radius_sequence_small (ltW r0) d0.
  exists N=> j Nj.
  have jd : 0 < rj j < d by rewrite rj0 small.
  have := close (rj j) jd.
  rewrite allard_ball_density_finite ?rj0 ?finite ?(ltW (rj_lt j)) // lee_fin.
  have qE : fine (mu (cb a (rj j))) / (alpha * rj j ^+ k) = q j / alpha.
    by rewrite /q invfM; ring.
  rewrite qE ler_pdivrMr // => q_le.
  have q_ge := lower (rj j) (rj0 j) (ltW (rj_lt j)).
  have alphaE : (c + e / 2 / alpha) * alpha = c * alpha + e / 2.
    by rewrite mulrDl divfK ?gt_eqF.
  rewrite alphaE in q_le.
  rewrite mulrC in q_ge.
  have diffE : (r^+k)^-1 * fine (mu (cb a r)) - q j - L = - (q j - c * alpha).
    by rewrite /L; ring.
  by rewrite diffE normrN ger0_norm ?subr_ge0 //; lra.
exact (real_nonnegative_increasing_integral_limit measure_ambient f_ge0 f_mono f_limit
  integral_f q_limit).
Qed.

(** Source for [allard_5_1_2_upper_semicontinuous]: blueprint corollary
    al:5.1(2), last sentence: Theta^k(||V||, .) is upper semicontinuous on
    U for stationary V in V_k(U). If x in U and Theta^k(||V||, x) < b,
    then Theta^k(||V||, y) exists and is less than b for every y in a
    neighbourhood of x. Direct formalisation. *)
Theorem allard_5_1_2_upper_semicontinuous (x : X) (c b : R) :
  open U -> @allard_local_varifold R n k U V -> variation U = 0%E -> U x ->
  partial_function_graph (metric_density k mu) x c%:E -> c < b ->
  exists2 d : R, 0 < d & forall y : X, mdist x y < d -> U y /\
    exists2 c' : R, partial_function_graph (metric_density k mu) y c'%:E & c' < b.
Proof.
move=> open_U is_V stationary Ux density cb_lt.
have zero := allard_stationary_local_zero is_V stationary.
have finite_local (C : set X) : compact C -> C `<=` U -> (variation C < +oo)%E.
  by move=> _ C_U; rewrite zero // ltey.
have measure_ambient : is_measure ambient := measure_pushforward_is_measure set_val is_V.1.
have measure_mu := measure_pushforward_is_measure pi measure_ambient.
have mu_ge0 (A : set X) : (0 <= mu A)%E := measure_nonnegative measure_mu _.
have alpha0 : 0 < alpha := (euclidean_unit_ball_volumeE R k).2.
have [rho rho0 near_U] := (metricType_numDomainType.nbhs_mdistP x U).1
  (open_nbhs_nbhs (conj open_U Ux)).
have {}rho0 : (0 : R) < rho by [].
have upper : (positive_radius_upper_limit (metric_ball_density k mu x) <= c%:E)%E.
  by change (upper_metric_density k mu x <= c%:E)%E; rewrite density.1.
have gap0 : 0 < (b - c) / 2 by rewrite divr_gt0 // subr_gt0.
have [d0 [d00 close]] := positive_radius_upper_finite_approximation upper gap0.
pose t := Num.min (d0 / 2) (rho / 2).
have t0 : 0 < t by rewrite lt_min !divr_gt0.
have t_d0 : t < d0 by rewrite gt_min; apply/orP; left; lra.
have t_rho : t < rho by rewrite gt_min; apply/orP; right; lra.
have cb_t : cb x t `<=` U.
  by move=> z hz; apply: near_U; exact: le_lt_trans hz t_rho.
have finite_t : mu (cb x t) \is a fin_num.
  rewrite ge0_fin_numE ?mu_ge0 //.
  exact: (allard_local_weight_compact_finite open_U is_V finite_local
    (@euclidean_closed_metric_ball_compact R n x t) cb_t).
pose M := fine (mu (cb x t)).
have M0 : 0 <= M := fine_ge0 (mu_ge0 _).
have tk0 : 0 < t^+k := exprn_gt0 k t0.
have M_lt : M < alpha * b * t^+k.
  have := close t (introT andP (conj t0 t_d0)).
  rewrite allard_ball_density_finite // lee_fin ler_pdivrMr ?mulr_gt0 // => M_le.
  have A0 : 0 < alpha * t^+k by rewrite mulr_gt0.
  have bA : alpha * b * t^+k = b * (alpha * t^+k) by ring.
  by rewrite bA; apply: le_lt_trans M_le _; rewrite ltr_pM2r //; lra.
have [s [s0 s_lt M_s]] : exists s, [/\ 0 < s, s < t & M < alpha * b * s^+k].
  apply: contrapT=> none.
  have b0 : 0 <= alpha * b.
    rewrite leNgt; apply/negP=> neg.
    have : alpha * b * t^+k < 0 by rewrite pmulr_llt0.
    lra.
  have t2 : 0 < t / 2 by rewrite divr_gt0.
  have t2_lt : t / 2 < t by lra.
  have small s : t / 2 <= s -> s < t -> alpha * b * s^+k <= M.
    move=> lo hi; rewrite leNgt; apply/negP=> M_lt_s; apply: none; exists s.
    by split=> //; lra.
  by have := allard_power_left_limit b0 t2 t2_lt small; rewrite leNgt M_lt.
exists (t - s); first by rewrite subr_gt0.
move=> y xy.
have y_U : U y by apply: near_U; change (mdist x y < rho); lra.
split=> //.
have ball_inside : cb y s `<=` cb x t.
  move=> z hz; rewrite /metric_closed_ball /=.
  apply: le_trans (metric_triangle x y z) _.
  rewrite /metric_closed_ball /= in hz; lra.
have cb_s : cb y s `<=` U := subset_trans ball_inside cb_t.
have [c' [density' _ integral]] := allard_5_1_2 open_U is_V stationary s0 cb_s.
exists c' => //.
have integral0 := allard_real_integral_ge0 measure_ambient (@allard_5_1_2_annulus_ge0 y 0 s)
  integral.
have mono : (mu (cb y s) <= mu (cb x t))%E := measure_mono measure_mu ball_inside.
have finite_s : mu (cb y s) \is a fin_num.
  rewrite ge0_fin_numE ?mu_ge0 //; apply: le_lt_trans mono _.
  by rewrite -ge0_fin_numE ?mu_ge0.
have mass_le : fine (mu (cb y s)) <= M by rewrite /M fine_le.
have sk0 : 0 < s^+k := exprn_gt0 k s0.
have c'_le : c' * alpha <= (s^+k)^-1 * M.
  apply: le_trans (_ : c' * alpha <= (s^+k)^-1 * fine (mu (cb y s))) _; first lra.
  by rewrite ler_wpM2l // invr_ge0 ltW.
have : (s^+k)^-1 * M < alpha * b.
  by rewrite mulrC ltr_pdivrMr.
nra.
Qed.

End Domain.

End AllardMonotonicityDensity.
