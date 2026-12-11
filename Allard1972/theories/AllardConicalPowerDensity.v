(** Allard (1972), end of the proof of 5.2(2)(b), p. 447.
    The measure with density k t^(-k-1) on [a,b) has
    primitive a^(-k)-t^(-k) on [a,b]. The half-open
    convention keeps the cumulative value at a equal to zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals ereal topology normedtype ring.
From Federer Require Import RealMetricBackground CumulativeIntegrationByParts LebesgueScalarMeasure
  TopologicalBorel BorelRegularMeasureUP HalfOpenIntervalAgreement ExtendedRealOrderTopology CountableOrderIntervals
  MeasureUP MeasureBasic MeasureDensity MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasureIntegralUniqueness
  DerivationIntegral RealTotalCharacteristicBounds MeasurableFunctionUP MeasurableZeroExtension
  MeasurableGraphEquivalence ContinuousRadonDensity ContinuousRealIntegrandMeasurable
  SummableRealFunctionUP PartialZeroExtension
  PartialFunctionUP PartialExtendedOrderLoci.
From Allard Require Import AllardConicalPowerPrimitive.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConicalPowerDensity.
Variables (R : realType) (k : nat) (a b : R).
Local Notation S := (real_line_metric R).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation power t := ((t^+k)^-1).

Definition allard_5_2_2_radial_reciprocal_power (t : S) : R := ((Num.max a t)^+k.+1)^-1.
Local Notation w := allard_5_2_2_radial_reciprocal_power.
Local Notation g := (left_half_open_integrand a b (fun t : S => k%:R*w t)).
Local Notation alpha := (measure_with_density L (real_total_integrand g)).
Local Notation left_ray t := [set x : S | x < t].

Lemma allard_5_2_2_radial_reciprocal_power_continuous : 0 < a -> continuous (w : S -> S).
Proof.
move=> a0 t.
have max_cont := @continuous_max R S (fun _ => a) id t ltac:(exact: cvg_cst) cvg_id.
have pow_cont m : {for t, continuous (fun x : S => ((Num.max a x)^+m : S))}.
  elim: m=> [|m IH].
  - have h : (fun x : S => ((Num.max a x)^+0 : S)) = (fun _ => (1 : S)) by apply: funext=> x; rewrite expr0.
    by rewrite h; exact: cvg_cst.
  - have h : (fun x : S => ((Num.max a x)^+m.+1 : S)) = (fun x : S => Num.max a x*(Num.max a x)^+m)
      by apply: funext=> x; rewrite exprS.
    by rewrite h; exact: (@continuousM R S (fun x => Num.max a x) (fun x => (Num.max a x)^+m) t max_cont IH).
apply: (@continuousV R S (fun x => (Num.max a x)^+k.+1) t).
  have max0 : 0 < Num.max a t by rewrite lt_max a0.
  exact: lt0r_neq0 (exprn_gt0 k.+1 max0).
exact: pow_cont.
Qed.

Theorem allard_5_2_2_radial_power_density : (0 < k)%N -> 0 < a -> a < b ->
  [ /\ is_measure alpha, is_measure_measurable_function L (real_total_integrand g),
    measure_almost_everywhere L (partial_extended_nonnegative_locus (real_total_integrand g)),
    (forall t, measure_measurable alpha (left_ray t)) &
    forall t, a <= t -> t <= b -> alpha (left_ray t) = (power a-power t)%:E ].
Proof.
move=> k0 a0 ab.
have measure_L := @lebesgue_scalar_is_measure R.
have positive : measure_almost_everywhere L (partial_extended_nonnegative_locus (real_total_integrand g)).
  apply: (@real_total_nonnegative_almost R S L measure_L g)=> t.
  rewrite /left_half_open_integrand; case: ifP=> [_|_]; last exact: lexx.
  change (is_true (0 <= (k%:R:R) * ((Num.max a t)^+k.+1)^-1)).
  apply: mulr_ge0; first exact: ler0n.
  rewrite invr_ge0; apply: exprn_ge0.
  by rewrite le_max (ltW a0).
have measure_alpha := measure_with_density_is_measure measure_L positive.
have measurable_cut : measure_measurable L (`[a,b[%classic : set S).
  exact: (borel_regular_borel_measurable measure_L (lebesgue_scalar_borel_regular R) (half_open_interval_borel a b)).
have continuous_kw : continuous (fun t : S => (k%:R*w t : S)).
  move=> t.
  have constant : {for t, continuous (fun _ : S => (k%:R : S))} by exact: cvg_cst.
  have radial : {for t, continuous (w : S -> S)}.
    exact: (allard_5_2_2_radial_reciprocal_power_continuous a0).
  exact: (@continuousM R S (fun _ => k%:R) (w : S -> S) t constant radial).
have measurable_kw := @continuous_real_integrand_measurable R S L (fun t => k%:R*w t) measure_L
  (lebesgue_scalar_borel_regular R) continuous_kw.
have measurable_g : is_measure_measurable_function L (real_total_integrand g).
  have zero_extension := @measurable_zero_extension R S (extended_real_line R) L measure_L 0%E
    (`[a,b[%classic : set S) _ measurable_cut measurable_kw.
  apply: (measurable_function_graph_equivalent _ zero_extension)=> t z.
  rewrite partial_function_zero_extension_graph !real_total_integrand_graph /left_half_open_integrand /= in_itv /=.
  by case: ifP=> in_interval; split=> //; [move=> [[_ ->]|[bad _]] //|by left; split|move=> [[bad _]|[_ ->]] //|by right; split].
have measure_left t : measure_measurable L (left_ray t).
  by apply: (borel_regular_open_measurable (lebesgue_scalar_borel_regular R)); exact: order_strict_lower_ray_open.
split=> //.
- move=> t; exact: (measure_with_density_measurable measure_L positive (measure_left t)).
- move=> t at' tb.
  have actual := @nonnegative_density_subset_integral R S L (real_total_integrand g) (left_ray t)
    measure_L measurable_g positive (measure_left t).
  have primitive := @allard_5_2_2_radial_power_primitive R k a b t k0 a0 ab at' tb.
  apply: (measure_integral_unique actual).
  apply: (measure_integral_almost_equal measure_L primitive).
  apply: (@measure_null_subset R S L measure_L _ [set t] _ (lebesgue_scalar_singleton t)).
  move=> x fails; apply: contrapT=> not_endpoint; apply: fails.
  have different : x != t by apply/eqP; exact: not_endpoint.
  have same_bounds : (`[a,t]%classic : set S) x <-> a <= x /\ x < t.
    rewrite /= in_itv /=; split.
    - move=> /andP [ax xt]; split=> //.
      by rewrite lt_neqAle different xt.
    - by move=> [ax xt]; rewrite ax (ltW xt).
  case: (pselect ((`[a,t]%classic : set S) x))=> in_segment.
  - have [ax xt] := same_bounds.1 in_segment.
    exists (k%:R*((x^+k.+1)^-1))%:E; split.
    + rewrite partial_function_zero_extension_graph; left; by rewrite real_total_integrand_graph.
    + rewrite partial_function_zero_extension_graph; left; split; first exact: xt.
      by rewrite real_total_integrand_graph /left_half_open_integrand ax (lt_le_trans xt tb) /w (max_r ax).
  - exists 0%E; split.
    + by rewrite partial_function_zero_extension_graph; right.
    + rewrite partial_function_zero_extension_graph.
      case: (pselect (left_ray t x))=> lower; last by right.
      left; split=> //.
      rewrite real_total_integrand_graph /left_half_open_integrand; case: ifP=> // /andP [ax xb].
      by exfalso; apply: in_segment; exact: same_bounds.2 (conj ax lower).
Qed.

End ConicalPowerDensity.
