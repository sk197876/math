(** Allard (1972), proof of 5.1(1), p. 445.
    Apply Federer 2.6.7 to the two derivative
    measures of the absolutely continuous factor.
    Restore its value at the left endpoint and keep
    the right endpoint atom of the radial measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype ring.
From Federer Require Import RealMetricBackground LebesgueScalarMeasure
  EuclideanLebesgueHaar ExtendedRealOrderTopology MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP MeasureAlmostBasic
  RadonMeasureUP MeasureIntegralUP MeasureDensity MeasurableFunctionUP SummableRealFunctionUP
  SummableRealArithmetic MeasureCharacteristicIntegral CharacteristicFunctionUP
  CumulativeIntegrationByParts CumulativeFunctionPairUP
  RealOrderTriangle RealCumulativeTriangleIntegral RealFiniteDensityIntegral HalfOpenIntervalAgreement CountableOrderIntervals
  MeasurableZeroExtension MeasurableGraphEquivalence PartialFunctionUP PartialZeroExtension PartialExtendedOrderLoci
  BorelRegularMeasureUP.
From Allard Require Import AllardRadialCumulativeTest AllardRadialCumulativeDensity
  AllardRadialCumulativeFiniteness AllardRadialStieltjesParts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialIntervalParts.
Variables (R : realType) (a b : R).
Local Notation S := (real_line_metric R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Variables (beta : set S -> \bar R) (h d : S -> R).
Local Notation g := (@allard_closed_ray_cumulative R beta).
Local Notation p := (fun t : S => Num.max (d t) 0).
Local Notation q := (fun t : S => Num.max (-d t) 0).
Local Notation P := (measure_with_density lambda (real_total_integrand p)).
Local Notation Q := (measure_with_density lambda (real_total_integrand q)).
Local Notation A := [set t : S | (a <= t) && (t < b)].
Local Notation B := [set t : S | a < t /\ t <= b].

Theorem allard_radial_interval_parts :
  is_measure beta -> is_radon_measure beta -> beta [set t : S | t < 0] = 0%E ->
  is_measure P -> is_radon_measure P -> is_measure Q -> is_radon_measure Q ->
  is_measure_measurable_function lambda (real_total_integrand p) ->
  is_measure_measurable_function lambda (real_total_integrand q) ->
  a <= b ->
  (forall t : S, a <= t -> t <= b -> exists u v : R,
    [ /\ P [set x : S | x < t] = u%:E, Q [set x : S | x < t] = v%:E &
      u-v = h t-h a ]) ->
  exists I J : R,
    [ /\ is_measure_integral beta (real_total_integrand (right_half_open_integrand a b h)) I%:E,
      is_measure_integral lambda
        (real_total_integrand (left_half_open_integrand a b (fun t => g t*d t))) J%:E &
      I+J = g b*h b-g a*h a ].
Proof.
move=> measure_beta radon_beta negative_null measure_P radon_P measure_Q radon_Q meas_p meas_q ordered prefix.
pose cp t := fine (P [set x : S | x < t]).
pose cq t := fine (Q [set x : S | x < t]).
have data t : a <= t -> t <= b ->
  [ /\ P [set x : S | x < t] = (cp t)%:E,
    Q [set x : S | x < t] = (cq t)%:E & cp t-cq t = h t-h a ].
  move=> lower upper; have [u [v [pu qv diff]]] := prefix t lower upper.
  by rewrite /cp /cq pu qv.
have cumul_g t : beta [set x : S | x <= t] = (g t)%:E :=
  (allard_radial_cumulative_finite measure_beta radon_beta negative_null t).1.
have cp_g : @is_cumulative_function_pair R P beta a b cp g.
  constructor; last by move=> t _ _; exact: cumul_g.
  move=> t lo hi; change (P [set x : S | x < t] = (cp t)%:E).
  by have [hp _ _] := data t lo hi.
have cq_g : @is_cumulative_function_pair R Q beta a b cq g.
  constructor; last by move=> t _ _; exact: cumul_g.
  move=> t lo hi; change (Q [set x : S | x < t] = (cq t)%:E).
  by have [_ hq _] := data t lo hi.
have [I [Jp [Jq [integral_I integral_p integral_q identity]]]] :=
  @allard_radial_stieltjes_parts R P Q beta a b cp cq g
    measure_P measure_Q measure_beta radon_P radon_Q radon_beta ordered cp_g cq_g.
have a_measurable : measure_measurable lambda A.
  exact: (borel_regular_borel_measurable hL (lebesgue_scalar_borel_regular R)
    (@half_open_interval_borel R a b)).
pose g_cut := left_half_open_integrand a b g.
have meas_g : is_measure_measurable_function lambda (real_total_integrand g_cut).
  have hg := allard_radial_cumulative_density_measurable measure_beta radon_beta negative_null.
  have extension := @measurable_zero_extension R S (extended_real_line R) lambda hL 0%E A
    (real_total_integrand g) a_measurable hg.
  apply: (measurable_function_graph_equivalent _ extension)=> t z.
  rewrite partial_function_zero_extension_graph !real_total_integrand_graph /g_cut /left_half_open_integrand.
  rewrite /=; case: ifP=> in_interval.
  - by split; [move=> [[_ he]|[outside _]]; [exact: he | exfalso; apply: outside] | move=> he; left; split].
  - split.
    + by move=> [[inside _]|[_ ->]]; [discriminate inside |].
    + by move=> <-; right; split.
have transfer (f : S -> R) j :
    (forall x, 0 <= f x) -> is_measure_measurable_function lambda (real_total_integrand f) ->
    is_measure_integral (measure_with_density lambda (real_total_integrand f)) (real_total_integrand g_cut) j%:E ->
    is_measure_integral lambda (real_total_integrand (fun t => g_cut t*f t)) j%:E.
  move=> positive_f measurable_f integral_f.
  have positive_ae : measure_almost_everywhere lambda (partial_extended_nonnegative_locus (real_total_integrand f)).
    apply: (measure_almost_everywhere_mono hL _ (measure_almost_everywhere_true hL))=> t _.
    by exists (f t)%:E; split; [rewrite real_total_integrand_graph | rewrite lee_fin].
  exact: ((@real_finite_density_integral_iff R S lambda _ hL f g_cut (measure_with_density_laws lambda _)
    measurable_f positive_ae meas_g j%:E).1 integral_f).
have positive_p t : 0 <= p t by rewrite le_max lexx orbT.
have positive_q t : 0 <= q t by rewrite le_max lexx orbT.
have product_p := transfer p Jp positive_p meas_p integral_p.
have product_q := transfer q Jq positive_q meas_q integral_q.
have integral_J := real_total_integral_subtract hL product_p product_q.
have integrands : (fun t : S => g_cut t * p t - g_cut t * q t) =
    left_half_open_integrand a b (fun t => g t * d t).
  apply: funext=> t; rewrite -mulrBr.
  have -> : p t-q t = d t.
    change (Num.max (d t) 0 - Num.max (-d t) 0 = d t).
    case: (lerP 0 (d t))=> ht.
    - have ng : -d t <= 0 by rewrite oppr_le0.
      have p_value : Num.max (d t) 0 = d t by exact (max_l ht).
      have q_value : Num.max (-d t) 0 = 0 by exact (max_r ng).
      by rewrite ?p_value ?q_value ?subr0.
    - have ng : 0 <= -d t by rewrite oppr_ge0; exact: ltW ht.
      have p_value : Num.max (d t) 0 = 0 by exact (max_r (ltW ht)).
      have q_value : Num.max (-d t) 0 = -d t by exact (max_l ng).
      by rewrite ?p_value ?q_value ?sub0r ?opprK.
  by rewrite /g_cut /left_half_open_integrand; case: ifP=> // _; rewrite mul0r.
rewrite integrands in integral_J.
have meas_ray t : measure_measurable beta [set x : S | x <= t].
  have -> : [set x : S | x <= t] = ~` [set x : S | t < x].
    by apply/seteqP; split=> x /=; rewrite leNgt; move/negP.
  exact: measure_measurable_complement (radon_open_measurable radon_beta (order_strict_upper_ray_open t)).
have measurable_B := @lower_closed_rays_right_interval R beta measure_beta meas_ray a b.
have value_B := @lower_closed_interval_measure R beta measure_beta a b (g a) (g b)
  ordered (meas_ray a) (cumul_g a) (cumul_g b).
pose one_B := right_half_open_integrand a b (fun _ => 1).
have integral_one : is_measure_integral beta (real_total_integrand one_B) (g b-g a)%:E.
  rewrite -value_B.
  exact: (@measure_characteristic_integral R S beta measure_beta B one_B (right_half_open_characteristic a b) measurable_B).
have integral_h := real_total_integral_add measure_beta integral_I
  (real_total_integral_scale measure_beta (h a) integral_one).
have restore : (fun t => right_half_open_integrand a b (fun u => cp u-cq u) t+h a*one_B t) =
    right_half_open_integrand a b h.
  apply: funext=> t; rewrite /one_B /right_half_open_integrand.
  case: ifP=> in_B.
  - have /andP [lo hi] := in_B.
    by have [_ _ diff] := data t (ltW lo) hi; rewrite diff ?mulr1 subrK.
  - by rewrite ?mulr0 ?addr0.
rewrite restore in integral_h.
exists (I+h a*(g b-g a)), (Jp-Jq); split=> //.
have [_ _ diff_b] := data b ordered (lexx b).
have [_ _ diff_a] := data a (lexx a) ordered.
rewrite (addrAC I (h a*(g b-g a)) (Jp-Jq)) identity diff_b diff_a.
ring.
Qed.

End RadialIntervalParts.
