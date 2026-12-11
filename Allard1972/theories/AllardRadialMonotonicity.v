(** Allard (1972), 5.1(1) and 5.1(2), pp. 443–446, centred at zero.
    For a varifold with globally Radon first variation, combine
    the two interval identities for the printed integrating
    factor. Keep the annulus open at the inner radius and
    closed at the outer radius. The common argument takes the
    logarithmic rate as a bounded measurable function with
    nu(t) = t mu(t) rate(t). If 0 < dist(0, spt ||V||) < r, the rate is
    nu(t) / (t mu(t)) (5.1(1)). If ||delta V|| vanishes on the outer
    ball, the rate is zero and no lower bound on the mass is needed
    (proof of 5.1(2)). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology normedtype ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom TensorUP RealMetricBackground MetricClosedBalls LebesgueScalarMeasure
  CumulativeIntegrationByParts MeasureUP MeasureBasic MeasureSupport MeasureSubsetIntegral
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasurableFunctionUP SummableRealFunctionUP PartialFunctionUP PartialFunctionBasic
  MeasurableGraphEquivalence MeasurableTotalBasic ExtendedFiniteProjectionBorel
  ExtendedRealOrderTopology RadonMeasureUP RealPowerSuccessor RealPowerNaturalHausdorff
  RealPowerContinuity RealExponentialUP RealExponentialSealed PartialZeroExtension
  EuclideanLebesgueHaar StieltjesDaniellIntegral IntervalBumpFunctions RadonBorelRegularity
  MeasureAlmostUP MeasureAlmostBasic MeasurableZeroExtension CharacteristicFunctionUP
  CharacteristicFunctionConstruction BoundedSubsetSummability BVCurveMeasurable TopologicalBorel
  BorelFunctionUP BorelRegularMeasureUP MeasurableRealEmbedding MeasureConullZeroIntegral
  BorelFunctionBasic EuclideanClosedBallCompact MeasureIntegralComparison
  PartialExtendedOrderLoci.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardRadialCumulativeMeasures AllardRadialVariationCumulative AllardRadialCumulativeTest
  AllardRadialCumulativeDensity AllardRadialDerivativeCumulative AllardRadialDistributionBalance
  AllardRadialMeasureData AllardRadialLogarithmicRate AllardRadialRateIntegrability
  AllardRadialLogPrimitive AllardRadialPrimitiveBound AllardRadialIntegratingFactor
  AllardRadialFactorDerivative AllardRadialFactorLipschitz AllardRadialCompactFactor
  AllardRadialIntervalDerivative AllardRadialBoundedDerivativeMeasures AllardRadialIntervalParts
  AllardRadialIntervalBalance AllardRadialEndpointBalance AllardRadialHalfOpenBorel
  AllardRadialAnnulusIntegral AllardRadialStieltjesIdentity AllardRadialKappa
  AllardRadialNormalDensity AllardRadialFirstVariation AllardRadialStationaryMoment
  AllardRadialVariationBound AllardRadialExponentialComparison.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialMonotonicity.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation S := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n k).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation cb r := (@metric_closed_ball R X 0 r).
Local Notation idE := (hom_of_linear (linear_id E)).
Local Notation radius := (@allard_bundle_radius R n k).
Variable V : set GB -> \bar R.
Variables r s : R.
Local Notation variation := (total_first_variation V).
Local Notation mass := (allard_radial_mass_measure V).
Local Notation C := (@allard_closed_ray_cumulative R).
Local Notation mu t := (fine (varifold_weight V (cb t))).
Local Notation I := [set t : S | (r <= t) && (t <= s)].
Local Notation nu eta t := (allard_radial_variation_cumulative eta variation t).
Local Notation rate eta := (fun t : S => nu eta t/(t*mu t)).
Local Notation annulus u := (fun z : GB =>
  if (r < radius z) && (radius z <= s)
  then ((radius z)^+k.+2)^-1 * exp (u (radius z)) * N ((idE-(set_val z.2 : Hom E E)) z.1)^+2
  else 0).

(** A bounded measurable rate is summable on the compact radial interval. *)
Local Lemma allard_radial_bounded_rate_summable (q : S -> R) (M : R) :
  0 <= M -> is_measure_measurable_function lambda (real_total_integrand q) ->
  (forall t : S, I t -> `|q t| <= M) ->
  is_measure_summable lambda (partial_function_zero_extension 0%E I (real_total_integrand q)).
Proof.
move=> M0 measurable_q bounded.
pose f := real_total_integrand q.
pose g := partial_function_zero_extension 0%E I f.
have radon_L := allard_scalar_lebesgue_radon R.
have compact_I : @compact S I := @segment_compact R r s.
have measurable_I := radon_compact_measurable hL radon_L compact_I.
have finite_I := radon_compact_finite radon_L compact_I.
have [chi spec] := @characteristic_function_exists R S I.
have meas_g := @measurable_zero_extension R S (extended_real_line R) lambda hL 0%E I f
  measurable_I measurable_q.
apply: (@bounded_supported_partial_summable R S lambda g I chi M hL measurable_I finite_I spec M0
  meas_g).
apply: (measure_almost_everywhere_mono hL _ (measure_almost_everywhere_true hL))=> t _.
case: (pselect (I t))=> inside.
- exists (q t); split.
  + rewrite /g partial_function_zero_extension_graph; left; split; first exact: inside.
    by rewrite /f real_total_integrand_graph.
  + by rewrite (characteristic_on_set spec inside) mulr1; exact: bounded.
- exists 0; split.
  + by rewrite /g partial_function_zero_extension_graph; right; split.
  + by rewrite (characteristic_off_set spec inside) mulr0 normr0.
Qed.

(** The cancellation of the two Lebesgue integrals in the proof of 5.1(1),
    p. 445, written for any rate with nu(t) = t mu(t) rate(t). *)
Local Lemma allard_radial_rate_endpoint_balance (g v q f : S -> R) (A J K Q : R) :
  0 < r -> (forall t : S, r <= t -> t < s -> v t = t*g t*q t) ->
  is_measure_integral lambda
    (real_total_integrand (left_half_open_integrand r s (fun t => f t*(v t-k%:R*g t)))) A%:E ->
  is_measure_integral lambda (real_total_integrand
    (left_half_open_integrand r s (fun t => g t*(t*f t*(q t-k%:R/t))))) J%:E ->
  A+K-Q = 0 -> K+J = s*f s*g s-r*f r*g r ->
  s*f s*g s-r*f r*g r = Q.
Proof.
move=> r0 cancel integral_A integral_J distribution parts.
have same : left_half_open_integrand r s (fun t => g t*(t*f t*(q t-k%:R/t))) =
    left_half_open_integrand r s (fun t => f t*(v t-k%:R*g t)).
  apply: funext=> t; rewrite /left_half_open_integrand; case: ifP=> // /andP [rt ts].
  have t0 : t != 0 by rewrite gt_eqF // (lt_le_trans r0 rt).
  rewrite (cancel t rt ts) !mulrBr.
  have -> : g t * (t * f t * (k%:R / t)) = f t * (k%:R * g t) * (t / t) by ring.
  by rewrite divff // mulr1; congr (_ - _); ring.
rewrite same in integral_J.
have eq_AJ := EFin_inj (measure_integral_unique integral_A integral_J).
rewrite -eq_AJ in parts; lra.
Qed.

(** Source for [allard_radial_identity_core]: Allard 5.1(1), p. 445: the
    final step of the proof, for a bounded measurable rate q with
    nu(t) = t mu(t) q(t) on [r,s] and E = exp of the primitive of q.
    Proof step. *)
Theorem allard_radial_identity_core (eta : E -> E) (q : S -> R) (M : R) :
  is_varifold V -> is_radon_measure variation -> 0 < r -> r < s ->
  (forall x, N (eta x) <= 1) ->
  (forall v, is_measure_measurable_function variation
    (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))) ->
  allard_radial_distribution_profile_balance V eta ->
  0 < M -> (forall t : S, I t -> `|q t| <= M) ->
  is_measure_measurable_function lambda (real_total_integrand q) ->
  (forall t : S, I t -> nu eta t = t*mu t*q t) ->
  exists (u : S -> R) (a : R),
    [ /\ (forall t : S, I t -> is_measure_subset_integral lambda `[r,t]
        (real_total_integrand q) (u t)%:E),
      is_measure_integral V (real_total_integrand (annulus u)) a%:E &
      (s^+k)^-1 * mu s * exp (u s) - (r^+k)^-1 * mu r = a ].
Proof.
move=> is_V radon_Vdelta r0 rs bound_eta meas_eta distribution M0 bound measurable_rate cancel.
have [mass_data _ _] := allard_radial_measure_data is_V radon_Vdelta bound_eta meas_eta.
have mass_radius t : C mass t = mu t.
  by rewrite /C (allard_radial_cumulative_measuresE V t).1.
have summable := allard_radial_bounded_rate_summable (ltW M0) measurable_rate bound.
have raw_rate : @is_measure_measurable_function R S S lambda (partial_function_total q).
  have raw_extended : @is_measure_measurable_function R S (extended_real_line R) lambda
      (partial_function_total (fun t : S => (q t)%:E)).
    apply: (@measurable_function_graph_equivalent R S (extended_real_line R) lambda _ _ _
      measurable_rate)=> t z.
    by rewrite real_total_integrand_graph.
  exact: (@measurable_total_borel_postcomposition R S (extended_real_line R) S lambda hL
    (fun t : S => (q t)%:E) (fun u' => (fine u' : S)) raw_extended
    (@extended_finite_projection_borel R)).
have [u [u_r0 _ integrals derivative_u]] := @allard_radial_log_primitive R r s q (ltW rs) summable.
have lip_u := @allard_radial_log_primitive_lipschitz R r s M u q M0
  (fun t lo hi => bound t (introT andP (conj lo hi))) integrals.
have lip_u_segment (x y : S) : I x -> I y -> `|u x-u y| <= M * `|x-y|.
  by move=> /andP [rx xs] /andP [ry ys]; exact: lip_u x y rx xs ry ys.
have [L [L0 lip_factor]] :=
  @allard_radial_weighted_factor_lipschitz R k r s M u r0 (ltW rs) (ltW M0) lip_u_segment.
have [w [compact_w w_value]] := @allard_radial_compact_factor R k r s L u r0 (ltW rs) L0 lip_factor.
pose d := @allard_radial_interval_derivative R k r s q w.
have [zero_left [B [B0 bound_d]] meas_d integral_d] :=
  @allard_radial_interval_derivative_laws R k r s L M u q w r0 rs L0 (ltW M0)
    raw_rate bound compact_w w_value lip_factor derivative_u.
have [[mP rP] [mQ rQ] mp mq] := @allard_radial_bounded_derivative_measures R d B B0 bound_d meas_d.
pose f := @allard_radial_factor R k u.
pose h t := t*f t.
have cumul_d := @allard_radial_signed_derivative_cumulative R d r s h mP rP mQ rQ mp mq
  zero_left integral_d.
have [K [J [integral_K integral_J endpoints]]] := @allard_radial_interval_parts R r s mass h d
  (mass_data.1) (mass_data.2.1) (mass_data.2.2) mP rP mQ rQ mp mq (ltW rs) cumul_d.
have [A [K' [a [integral_A integral_K' integral_a collapse]]]] :=
  @allard_radial_distribution_interval_balance R n k V eta r s w is_V radon_Vdelta bound_eta
    meas_eta distribution r0 compact_w.
have replace_f (v : S -> R) :
    left_half_open_integrand r s (fun t => w t * v t) =
    left_half_open_integrand r s (fun t => f t * v t).
  apply: funext=> t; rewrite /left_half_open_integrand; case: ifP=> // /andP [rt ts].
  by rewrite (w_value t (introT andP (conj rt (ltW ts)))).
have replace_h : right_half_open_integrand r s (fun t : S => t*w t) =
    right_half_open_integrand r s h.
  apply: funext=> t; rewrite /right_half_open_integrand; case: ifP=> // /andP [rt ts].
  by rewrite (w_value t (introT andP (conj (ltW rt) ts))).
rewrite replace_h in integral_K'.
have K_eq := EFin_inj (measure_integral_unique integral_K' integral_K).
rewrite K_eq in collapse.
rewrite replace_f in integral_A.
have mass_fun : C mass = (fun t : S => mu t) by apply: funext=> t; exact: mass_radius.
rewrite mass_fun in integral_A integral_J endpoints.
have derivative_J :
    left_half_open_integrand r s (fun t => mu t*d t) =
    left_half_open_integrand r s (fun t => mu t*(t*f t*(q t-k%:R/t))).
  apply: funext=> t; rewrite /left_half_open_integrand /d /allard_radial_interval_derivative
    /left_half_open_integrand.
  case: ifP=> // in_J; rewrite ?in_J.
  have /andP [rt ts] := in_J.
  by rewrite (w_value t (introT andP (conj rt (ltW ts)))).
rewrite derivative_J in integral_J.
have endpoints2 : K+J = s*f s*mu s-r*f r*mu r by rewrite endpoints /h; ring.
have balance := @allard_radial_rate_endpoint_balance (fun t : S => mu t) (fun t : S => nu eta t)
  q f A J K a r0 (fun t rt ts => cancel t (introT andP (conj rt (ltW ts))))
  integral_A integral_J collapse endpoints2.
exists u, a; split.
- by move=> t /andP [rt ts]; exact: integrals t rt ts.
- have borel_profile := @allard_radial_half_open_borel R r s w compact_w.1.
  have normal_integral := (@allard_radial_normal_integral_transport R n k V _ is_V
    borel_profile a%:E).1 integral_a.
  have profile z : right_half_open_integrand r s w (radius z) * @radial_normal_term R n k z =
      annulus u z.
    rewrite -(allard_radial_annulus_profile r s u z).
    rewrite /right_half_open_integrand; case: ifP=> // /andP [rt ts].
    have t0 := lt_trans r0 rt.
    rewrite (w_value _ (introT andP (conj (ltW rt) ts))).
    by rewrite /f /allard_radial_factor (real_power_negative_exponent _ t0)
      real_power_natural_exponent ?ltW.
  apply: (measure_integral_graph_equivalent _ normal_integral)=> z v.
  by rewrite !real_total_integrand_graph profile.
- have s0 := lt_trans r0 rs.
  rewrite !allard_radial_weighted_factor // in balance.
  rewrite !allard_radial_integrating_factor_power // u_r0
    (real_exponential_zero (@RealExponential.laws R)) mulr1 in balance.
  by rewrite -balance; ring.
Qed.

(** Source for [allard_radial_monotonicity_at_origin_mass]: Allard 5.1(1),
    pp. 443–445, with a = 0, under the weaker hypothesis ||V|| B(0,r) > 0
    in place of dist(0, spt ||V||) < r, for a varifold over R^n whose first variation
    is a Radon measure on R^n: if dist(0, spt ||V||) < r < s, then with
    E(rho) = exp int_r^rho delta V(kappa(V,0,t)) dL^1 t,
    s^(-k) ||V|| B(0,s) E(s) - r^(-k) ||V|| B(0,r)
      = int_{r < |x| <= s} |x|^(-k-2) |S_perp(x)|^2 E(|x|) dV(x,S).
    The field eta is that of 4.3(2). Supporting result (centred). *)
Theorem allard_radial_monotonicity_at_origin_mass :
  is_varifold V -> is_radon_measure variation -> 0 < r -> r < s ->
  0 < mu r ->
  exists (eta : E -> E) (u : S -> R) (a : R),
    [ /\ [ /\ forall x, N (eta x) <= 1,
        (forall v, is_measure_measurable_function variation
          (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))) &
        allard_radial_polar_representation V eta],
      (forall t : S, I t -> is_measure_integral variation
        (real_total_integrand (fun x : X =>
          @euclidean_inner_product R n (allard_radial_kappa V t x) (eta x)))
        (rate eta t)%:E),
      (forall t : S, I t -> is_measure_subset_integral lambda `[r,t]
        (real_total_integrand (rate eta)) (u t)%:E),
      is_measure_integral V (real_total_integrand (annulus u)) a%:E &
      (s^+k)^-1 * mu s * exp (u s) - (r^+k)^-1 * mu r = a ].
Proof.
move=> is_V radon_Vdelta r0 rs mass_r0.
have [eta [bound_eta meas_eta represents [distribution _]]] :=
  allard_radial_distribution_balance_with_measures is_V radon_Vdelta.
pose pos := allard_radial_positive_variation_measure eta variation.
pose neg := allard_radial_negative_variation_measure eta variation.
have [mass_data pos_data neg_data] :=
  allard_radial_measure_data is_V radon_Vdelta bound_eta meas_eta.
have measure_Vdelta := total_first_variation_is_measure is_V.
have mass_radius t : C mass t = mu t.
  by rewrite /C (allard_radial_cumulative_measuresE V t).1.
pose M := fine (variation (cb s))/mu r+1.
have M0 : 0 < M.
  have nonnegative := fine_ge0 (measure_nonnegative measure_Vdelta (cb s)).
  rewrite /M addrC.
  exact: ltr_wpDr (divr_ge0 nonnegative (ltW mass_r0)) ltr01.
have rate_bound (t : S) (rt : r <= t) (ts : t <= s) :=
  allard_radial_logarithmic_rate_bound is_V measure_Vdelta radon_Vdelta bound_eta meas_eta
    r0 mass_r0 rt ts.
have bound (t : S) : I t -> `|rate eta t| <= M.
  move=> /andP [rt ts].
  have upper : fine (variation (cb s))/mu r <= M by rewrite /M lerDl ler01.
  exact: le_trans (rate_bound t rt ts).2 upper.
pose q (t : S) := (C pos t-C neg t)/(t*C mass t).
have rateE : q = rate eta.
  by apply: funext=> t; rewrite /q mass_radius /allard_radial_variation_cumulative /pos /neg /C.
have measurable_rate : is_measure_measurable_function lambda (real_total_integrand q) :=
  allard_radial_logarithmic_rate_measurable mass_data pos_data neg_data.
rewrite rateE in measurable_rate.
have positive_mass (t : S) : r <= t -> t <= s -> 0 < mu t.
  move=> rt ts.
  have rt0 : 0 < t := lt_le_trans r0 rt.
  have inv_positive : 0 < t^-1 by rewrite invr_gt0.
  have prod := mulr_gt0 (rate_bound t rt ts).1 inv_positive.
  by rewrite mulrAC mulfV ?gt_eqF // mul1r in prod.
have cancel (t : S) : I t -> nu eta t = t*mu t*rate eta t.
  move=> /andP [rt ts]; have := (rate_bound t rt ts).1.
  by move=> /gt_eqF /negbT nonzero; rewrite mulrC divfK.
have [u [a [integrals integral_a balance]]] := allard_radial_identity_core is_V radon_Vdelta r0 rs
  bound_eta meas_eta distribution M0 bound measurable_rate cancel.
exists eta, u, a; split=> //.
move=> t /andP [rt ts].
exact: allard_radial_kappa_integral is_V radon_Vdelta bound_eta meas_eta
  (lt_le_trans r0 rt) (positive_mass t rt ts).
Qed.

(** Source for [allard_radial_monotonicity_at_origin]: Allard 5.1(1),
    pp. 443–445, with a = 0, for a varifold over R^n whose first variation
    is a Radon measure on R^n: if dist(0, spt ||V||) < r < s, the formula
    of [allard_radial_monotonicity_at_origin_mass] holds. Direct
    formalisation (centred). *)
Theorem allard_radial_monotonicity_at_origin :
  is_varifold V -> is_radon_measure variation -> 0 < r -> r < s ->
  (exists x : X, measure_support (varifold_weight V) x /\ mdist (0 : X) x < r) ->
  exists (eta : E -> E) (u : S -> R) (a : R),
    [ /\ [ /\ forall x, N (eta x) <= 1,
        (forall v, is_measure_measurable_function variation
          (real_total_integrand (fun x : X => @euclidean_inner_product R n v (eta x)))) &
        allard_radial_polar_representation V eta],
      (forall t : S, I t -> is_measure_integral variation
        (real_total_integrand (fun x : X =>
          @euclidean_inner_product R n (allard_radial_kappa V t x) (eta x)))
        (rate eta t)%:E),
      (forall t : S, I t -> is_measure_subset_integral lambda `[r,t]
        (real_total_integrand (rate eta)) (u t)%:E),
      is_measure_integral V (real_total_integrand (annulus u)) a%:E &
      (s^+k)^-1 * mu s * exp (u s) - (r^+k)^-1 * mu r = a ].
Proof.
move=> is_V radon_Vdelta r0 rs near_support.
exact: allard_radial_monotonicity_at_origin_mass is_V radon_Vdelta r0 rs
  (allard_radial_mass_positive_from_support is_V near_support).
Qed.

(** Source for [allard_radial_stationary_identity_at_origin]: proof of
    Allard 5.1(2), p. 446, with a = 0: if ||delta V|| B(0,s) = 0, then
    nu = 0 and the factor t^(-k-1) is admissible for 0 < r < s, also when
    ||V|| B(0,r) = 0:
    s^(-k) ||V|| B(0,s) - r^(-k) ||V|| B(0,r)
      = int_{r < |x| <= s} |x|^(-k-2) |S_perp(x)|^2 dV(x,S).
    Proof step. *)
Theorem allard_radial_stationary_identity_at_origin :
  is_varifold V -> is_radon_measure variation -> 0 < r -> r < s ->
  variation (cb s) = 0%E ->
  exists a : R,
    is_measure_integral V (real_total_integrand (fun z : GB =>
      if (r < radius z) && (radius z <= s)
      then ((radius z)^+k.+2)^-1 * N ((idE-(set_val z.2 : Hom E E)) z.1)^+2
      else 0)) a%:E /\
    (s^+k)^-1 * mu s - (r^+k)^-1 * mu r = a.
Proof.
move=> is_V radon_Vdelta r0 rs stationary.
have [eta [bound_eta meas_eta _ [distribution _]]] :=
  allard_radial_distribution_balance_with_measures is_V radon_Vdelta.
have measurable_zero : is_measure_measurable_function lambda
    (real_total_integrand (fun _ : S => 0 : R)).
  have raw := @borel_map_measure_measurable R S S lambda (fun _ : S => (0 : S)) hL
    (lebesgue_scalar_borel_regular R) (continuous_borel_function (@cst_continuous _ _ (0 : S))).
  apply: (measurable_function_graph_equivalent _ (measurable_total_real_embedding hL raw))=> t z.
  by rewrite real_total_integrand_graph.
have cancel (t : S) : I t -> nu eta t = t*mu t*0.
  move=> /andP [rt ts]; rewrite mulr0.
  exact: (allard_radial_stationary_moment is_V radon_Vdelta bound_eta meas_eta
    (lt_le_trans r0 rt) ts stationary).1.
have bound0 (t : S) : I t -> `|(fun _ : S => 0 : R) t| <= 1 by rewrite normr0 ler01.
have [u [a [integrals integral_a balance]]] := allard_radial_identity_core is_V radon_Vdelta r0 rs
  bound_eta meas_eta distribution ltr01 bound0 measurable_zero cancel.
have u_zero (t : S) : I t -> u t = 0.
  move=> inside; apply: EFin_inj.
  apply: (measure_integral_unique (integrals t inside)).
  apply: (measure_almost_zero_integral hL).
  apply: (measure_almost_everywhere_mono hL _ (measure_almost_everywhere_true hL))=> y _.
  rewrite /= partial_function_zero_extension_graph real_total_integrand_graph.
  match goal with |- (?A y /\ _) \/ _ => by case: (pselect (A y))=> inside_y; [left | right] end.
have s_inside : I s by rewrite /= lexx (ltW rs).
exists a; split; last first.
  by rewrite -balance (u_zero s s_inside) (real_exponential_zero (@RealExponential.laws R)) mulr1.
apply: (measure_integral_graph_equivalent _ integral_a)=> z v.
rewrite !real_total_integrand_graph; case: ifP=> // /andP [rz zs].
have z_inside : I (radius z) by rewrite /= (ltW rz) zs.
by rewrite (u_zero _ z_inside) (real_exponential_zero (@RealExponential.laws R)) mulr1.
Qed.

(** Source for [allard_radial_monotone_step_at_origin]: proof of
    Allard 5.1(3), p. 446, and of blueprint new:mono, with a = 0: if
    ||V|| B(0,r) > 0, 0 <= Lambda and ||delta V|| B(0,t) <= Lambda ||V|| B(0,t)
    for r <= t <= s, then |delta V(kappa(V,0,t))| <= Lambda by 4.3(2), and the
    right side of 5.1(1) is nonnegative; hence
    r^(-k) ||V|| B(0,r) exp(Lambda r) <= s^(-k) ||V|| B(0,s) exp(Lambda s).
    Proof step. *)
Theorem allard_radial_monotone_step_at_origin (Lambda : R) :
  is_varifold V -> is_radon_measure variation -> 0 < r -> r < s -> 0 < mu r -> 0 <= Lambda ->
  (forall t, r <= t <= s -> (variation (cb t) <= Lambda%:E * varifold_weight V (cb t))%E) ->
  (r^+k)^-1 * mu r * exp (Lambda * r) <= (s^+k)^-1 * mu s * exp (Lambda * s).
Proof.
move=> is_V radon_Vdelta r0 rs mass_r0 Lambda0 variation_bound.
have [eta [u [c [[bound_eta meas_eta _] _ integrals integral_c balance]]]] :=
  allard_radial_monotonicity_at_origin_mass is_V radon_Vdelta r0 rs mass_r0.
have measure_Vdelta := total_first_variation_is_measure is_V.
have [measure_weight radon_weight] := allard_3_1 is_V.
have compact_ball t := @euclidean_closed_metric_ball_compact R n 0 t.
have finite (rho : set X -> \bar R) t : is_measure rho -> is_radon_measure rho ->
    rho (cb t) \is a fin_num.
  move=> hm hr; rewrite ge0_fin_numE ?(measure_nonnegative hm) //.
  exact: (@radon_compact_finite R X rho hr (cb t) (compact_ball t)).
have positive_mass (t : S) : r <= t -> t <= s -> 0 < mu t.
  move=> rt ts.
  have h0 := (allard_radial_logarithmic_rate_bound is_V measure_Vdelta radon_Vdelta bound_eta
    meas_eta r0 mass_r0 rt ts).1.
  have inv_positive : 0 < t^-1 by rewrite invr_gt0 (lt_le_trans r0 rt).
  have prod := mulr_gt0 h0 inv_positive.
  by rewrite mulrAC mulfV ?gt_eqF ?(lt_le_trans r0 rt) // mul1r in prod.
have rate_le (t : S) : I t -> rate eta t <= Lambda.
  move=> inside; have /andP [rt ts] := inside.
  have t0 := lt_le_trans r0 rt.
  have tmu0 : 0 < t * mu t := mulr_gt0 t0 (positive_mass t rt ts).
  have bound_fine : fine (variation (cb t)) <= Lambda * mu t.
    have h := variation_bound t inside.
    rewrite -(fineK (finite _ t measure_Vdelta radon_Vdelta))
      -(fineK (finite _ t measure_weight radon_weight)) -EFinM lee_fin in h.
    exact: h.
  rewrite ler_pdivrMr //.
  apply: le_trans (ler_norm _) _.
  apply: le_trans (@allard_radial_variation_cumulative_bound R n variation eta t
    measure_Vdelta radon_Vdelta bound_eta meas_eta t0) _.
  have scaled : (t : R) * fine (variation (cb t)) <= t * (Lambda * mu t).
    by rewrite ler_wpM2l // ltW.
  by rewrite [Lambda * _]mulrCA.
have s_inside : I s by rewrite /= (ltW rs) lexx.
have bound_M (M : R) : Lambda < M -> u s <= M * (s - r).
  move=> lt_M.
  apply: (allard_radial_constant_rate_bound (ltW rs) (le_lt_trans Lambda0 lt_M) _
    (integrals s s_inside)).
  move=> t rt ts; apply: le_trans (rate_le t _) (ltW lt_M).
  by rewrite /= rt ts.
have u_le : u s <= Lambda * (s - r).
  rewrite leNgt; apply/negP=> gt_u.
  have sr0 : 0 < s - r by rewrite subr_gt0.
  pose d := (u s - Lambda * (s - r)) / 2 / (s - r).
  have d0 : 0 < d by rewrite /d !divr_gt0 ?subr_gt0.
  have key : (Lambda + d) * (s - r) = Lambda * (s - r) + (u s - Lambda * (s - r)) / 2.
    by rewrite mulrDl /d divfK ?gt_eqF.
  have := bound_M (Lambda + d); rewrite ltrDl d0 key=> /(_ isT) h.
  lra.
have c0 : 0 <= c.
  have zero : is_measure_integral V (real_total_integrand (fun _ : GB => 0 : R)) 0%E.
    apply: (measure_almost_zero_integral (varifold_measure is_V)).
    apply: (measure_almost_everywhere_mono (varifold_measure is_V) _
      (measure_almost_everywhere_true (varifold_measure is_V)))=> z _.
    by apply/real_total_integrand_graph.
  rewrite -lee_fin; apply: (measure_integral_monotone (varifold_measure is_V) zero integral_c).
  apply: (measure_almost_everywhere_mono (varifold_measure is_V) _
    (measure_almost_everywhere_true (varifold_measure is_V)))=> z _.
  exists 0%E, (annulus u z)%:E; split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin; case: ifP=> // _.
  apply: mulr_ge0; last exact: sqr_ge0.
  apply: mulr_ge0; last exact: ltW (real_exponential_positive (@RealExponential.laws R) _).
  by rewrite invr_ge0 exprn_ge0 // inner_norm_nonnegative.
have lower : (r^+k)^-1 * mu r <= (s^+k)^-1 * mu s * exp (u s) by lra.
have B0 : 0 <= (s^+k)^-1 * mu s.
  by rewrite mulr_ge0 ?invr_ge0 ?exprn_ge0 ?fine_ge0 ?(ltW (lt_trans r0 rs))
    ?(measure_nonnegative measure_weight).
exact: allard_radial_exponential_comparison B0 u_le lower.
Qed.

End RadialMonotonicity.
