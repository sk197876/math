(** Allard (1972), proof of 5.1(1), p. 445.
    For integration by parts, represent a compactly
    supported profile by the difference of the
    cumulative measures of its derivative parts. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype lra.
From Federer Require Import RealMetricBackground CompactSupportFunctionUP
  LebesgueScalarMeasure MeasureUP MeasureBasic
  MeasureDensity MeasureDensityUP MeasureDensityNullSets MeasureAlmostUP MeasureAlmostBasic PartialExtendedOrderLoci
  MeasureNullModification MeasureSubsetIntegral MeasureIntegralUP MeasurableFunctionUP
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUniqueness
  RealSubsetIntegralGraph RealFiniteDensityIntegral DensityCharacteristicIntegral
  ContinuousRealIntegrandMeasurable ContinuousRadonDensity MeasurableFiniteRealParts
  IntervalBumpFunctions BorelRegularMeasureUP RadonMeasureUP EuclideanLebesgueHaar
  HaarIntegralUP CovariantIntegralUP CovariantMeasureRadon
  TopologicalBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialDerivativeCumulative.
Variable R : realType.
Local Notation S := (real_line_metric R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Variable derivative : S -> R.
Local Notation pos := (fun t => Num.max (derivative t) 0).
Local Notation neg := (fun t => Num.max (-derivative t) 0).

Definition allard_radial_positive_derivative :=
  measure_with_density lambda (real_total_integrand pos).

Definition allard_radial_negative_derivative :=
  measure_with_density lambda (real_total_integrand neg).

Local Lemma derivative_parts_continuous :
  continuous (derivative : S -> S) ->
  continuous (pos : S -> S) /\ continuous (neg : S -> S).
Proof.
move=> continuous_d; split=> y.
- apply: (@continuous_max R S derivative (fun _ => 0) y).
  + exact: continuous_d y.
  + exact: cvg_cst.
- apply: (@continuous_max R S (fun x => -derivative x) (fun _ => 0) y).
  + exact: (@cvgN R [the pseudoMetricNormedZmodType R of R^o] S
      (nbhs y) (nbhs_filter y) derivative (derivative y) (continuous_d y)).
  + exact: cvg_cst.
Qed.

Lemma allard_scalar_lebesgue_radon :
  @is_radon_measure R S lambda.
Proof.
have [nu [haar measure_lambda representation regular]] := @lebesgue_scalar_left_haar R.
have covariant : @is_left_covariant_measure R S (fun x y : S => x+y) (fun _ => 1) lambda.
  exists nu; split.
  - exact: nonzero_invariant_integral_monotone haar.
  - exact: covariant_integral_law (nonzero_invariant_integral_invariant haar).
  - exact: measure_lambda.
  - exact: representation.
  - exact: regular.
apply: (@left_covariant_measure_radon R S (fun x y : S => x+y) (fun x : S => -x) (0 : S)
  (@real_additive_lch_group R) (fun _ => 1) lambda covariant).
left; exists [set x : S | (0 <= x) && (x <= 1)]; split.
- exact: (@segment_compact R 0 1).
- by rewrite (lebesgue_scalar_segment (@ler01 R)) subr0; apply/eqP; rewrite oner_neq0.
Qed.

Theorem allard_radial_derivative_measures_radon :
  continuous (derivative : S -> S) ->
  [ /\ is_measure allard_radial_positive_derivative,
    is_radon_measure allard_radial_positive_derivative,
    is_measure allard_radial_negative_derivative &
    is_radon_measure allard_radial_negative_derivative ].
Proof.
move=> continuous_d.
have pos0 x : 0 <= pos x by rewrite le_max lexx orbT.
have neg0 x : 0 <= neg x by rewrite le_max lexx orbT.
have [cont_pos cont_neg] := derivative_parts_continuous continuous_d.
have measure_lambda : @is_measure R S lambda := lebesgue_scalar_is_measure R.
have [open_layers compact_superset cover_layers] := @real_interval_cover R.
pose W := @real_interval_sequence R.
have compact_choice j : exists C : set S, compact C /\ W j `<=` C.
  by have [C hc hWC] := compact_superset j; exists C.
have [C compact_C] := choice compact_choice.
have cover_W : setT `<=` \bigcup_j W j.
  by move=> x _; have [j hx] := cover_layers x; exists j.
have cover_C : setT `<=` \bigcup_j C j.
  by move=> x /cover_W [j _ hx]; exists j=> //; exact: (compact_C j).2 x hx.
have density_radon (w : S -> R) :
    continuous (w : S -> S) -> (forall x, 0 <= w x) ->
    is_measure (measure_with_density lambda (real_total_integrand w)) /\
      is_radon_measure (measure_with_density lambda (real_total_integrand w)).
  move=> continuous_w nonnegative_w; split.
  - exact: (@measure_with_density_is_measure R S lambda measure_lambda _
      (@continuous_radon_density_nonnegative R S lambda measure_lambda w nonnegative_w)).
  - exact: (@continuous_radon_density_radon R S lambda measure_lambda allard_scalar_lebesgue_radon
      w continuous_w nonnegative_w C W (fun j => (compact_C j).1) open_layers
      (fun j => (compact_C j).2) cover_C cover_W).
have [pm pr] := density_radon _ cont_pos pos0.
have [nm nr] := density_radon _ cont_neg neg0.
by split.
Qed.

Lemma allard_radial_signed_derivative_cumulative (a b : R) (theta : S -> R) :
  is_measure allard_radial_positive_derivative ->
  is_radon_measure allard_radial_positive_derivative ->
  is_measure allard_radial_negative_derivative ->
  is_radon_measure allard_radial_negative_derivative ->
  is_measure_measurable_function lambda (real_total_integrand pos) ->
  is_measure_measurable_function lambda (real_total_integrand neg) ->
  (forall t : R, t < a -> derivative t = 0) ->
  (forall t : R, a <= t -> t <= b ->
    is_measure_subset_integral lambda `[a,t] (real_total_integrand derivative)
      (theta t - theta a)%:E) ->
  forall t : R, a <= t -> t <= b ->
  exists u v : R,
    [ /\ allard_radial_positive_derivative [set x : S | x < t] = u%:E,
      allard_radial_negative_derivative [set x : S | x < t] = v%:E &
      u-v = theta t-theta a ].
Proof.
move=> measure_pos radon_pos measure_neg radon_neg meas_pos meas_neg zero_left primitive t hat htb.
have measure_lambda := lebesgue_scalar_is_measure R.
pose I : set S := [set x : S | (a <= x) && (x <= t)].
pose B : set S := [set x | x < t].
have meas_I : measure_measurable lambda I.
  apply: (borel_regular_borel_measurable measure_lambda (lebesgue_scalar_borel_regular R)).
  exact: (closed_borel_set (@segment_closed_real R a t)).
have pos0 x : 0 <= pos x by rewrite le_max lexx orbT.
have neg0 x : 0 <= neg x by rewrite le_max lexx orbT.
have nonnegative (w : S -> R) : (forall x : S, 0 <= w x) ->
    measure_almost_everywhere lambda (partial_extended_nonnegative_locus (real_total_integrand w)).
  move=> w0.
  apply: (measure_almost_everywhere_mono measure_lambda _ (measure_almost_everywhere_true measure_lambda))=> x _.
  by exists (w x)%:E; split; [rewrite real_total_integrand_graph | rewrite lee_fin].
have nonnegative_pos := nonnegative pos pos0.
have nonnegative_neg := nonnegative neg neg0.
have law_pos := measure_with_density_laws lambda (real_total_integrand pos).
have law_neg := measure_with_density_laws lambda (real_total_integrand neg).
have compact_I : compact I := @segment_compact R a t.
have fin_pos : allard_radial_positive_derivative I \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_pos I)).
  exact: (@radon_compact_finite R S _ radon_pos I compact_I).
have fin_neg : allard_radial_negative_derivative I \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_neg I)).
  exact: (@radon_compact_finite R S _ radon_neg I compact_I).
pose u := fine (allard_radial_positive_derivative I).
pose v := fine (allard_radial_negative_derivative I).
have integral_pos : is_measure_subset_integral lambda I (real_total_integrand pos) u%:E.
  rewrite /u fineK //.
  exact: (measurable_density_subset_integral measure_lambda law_pos nonnegative_pos meas_pos meas_I).
have integral_neg : is_measure_subset_integral lambda I (real_total_integrand neg) v%:E.
  rewrite /v fineK //.
  exact: (measurable_density_subset_integral measure_lambda law_neg nonnegative_neg meas_neg meas_I).
have agree_rays (f : S -> R) (rho : set S -> \bar R) :
    is_measure rho -> is_measure_density lambda (real_total_integrand f) rho ->
    (forall x : R, x < a -> f x = 0) -> rho B = rho I.
  move=> measure_rho density_rho f_left.
  have null_t : rho [set t : S] = 0%E.
    exact: (measure_density_null_set measure_lambda density_rho (lebesgue_scalar_singleton t)).
  have null_zero := finite_real_density_zero_locus_null measure_lambda density_rho.
  apply: (@measure_null_modification_value R S rho measure_rho B I
    ([set t : S] `|` [set x | f x = 0]) (measure_null_union measure_rho null_t null_zero)).
  move=> x outside; split.
  - move=> lt_xt; apply/andP; split; last exact: ltW lt_xt.
    rewrite leNgt; apply/negP=> lt_xa.
    by apply: outside; right; exact: f_left lt_xa.
  - move=> /andP [_ le_xt]; change (is_true (x < t)); rewrite lt_def le_xt andbT.
    by apply/eqP=> eq_xt; apply: outside; left.
have eq_pos : allard_radial_positive_derivative B = allard_radial_positive_derivative I.
  by apply: (@agree_rays pos _ measure_pos law_pos)=> x hx; rewrite zero_left // maxxx.
have eq_neg : allard_radial_negative_derivative B = allard_radial_negative_derivative I.
  by apply: (@agree_rays neg _ measure_neg law_neg)=> x hx; rewrite zero_left // oppr0 maxxx.
exists u, v; split; [by rewrite eq_pos /u fineK | by rewrite eq_neg /v fineK |].
pose cut (f : S -> R) := fun x : S => if x \in I then f x else 0.
have convert f w : is_measure_subset_integral lambda I (real_total_integrand f) w <->
    is_measure_integral lambda (real_total_integrand (cut f)) w.
  apply: real_subset_integral_total.
  - by move=> x hx; rewrite /cut (mem_set hx).
  - move=> x hx.
    have outside_I : x \notin I by apply/negP=> /set_mem.
    by rewrite /cut (negbTE outside_I).
have difference := real_total_integral_subtract measure_lambda
  ((convert pos u%:E).1 integral_pos) ((convert neg v%:E).1 integral_neg).
have cut_equation : (fun x => cut pos x-cut neg x) = cut derivative.
  apply: funext=> x; rewrite /cut; case: ifP=> _; last exact: subrr 0.
  change (pos x - neg x = derivative x).
  case: (lerP 0 (derivative x))=> h.
  - have h' : -derivative x <= 0 by rewrite oppr_le0.
    by rewrite (max_l h) (max_r h') subr0.
  - have h' : 0 <= -derivative x by rewrite oppr_ge0; exact: ltW h.
    by rewrite (max_r (ltW h)) (max_l h') sub0r opprK.
rewrite cut_equation in difference.
have value := measure_integral_unique difference
  ((convert derivative _).1 (primitive t hat htb)).
exact: EFin_inj value.
Qed.

Lemma allard_radial_derivative_cumulative (a b : R) (theta : S -> R) :
  continuous (derivative : S -> S) ->
  (forall t : R, t <= a -> derivative t = 0) ->
  (forall t : R, a <= t -> t <= b ->
    is_measure_subset_integral lambda `[a,t] (real_total_integrand derivative)
      (theta t - theta a)%:E) ->
  forall t : R, a <= t -> t <= b ->
  exists u v : R,
    [ /\ allard_radial_positive_derivative [set x : S | x < t] = u%:E,
      allard_radial_negative_derivative [set x : S | x < t] = v%:E & u-v = theta t-theta a ].
Proof.
move=> continuous_d zero_left primitive t lower upper.
have [measure_pos radon_pos measure_neg radon_neg] := allard_radial_derivative_measures_radon continuous_d.
have [cont_pos cont_neg] := derivative_parts_continuous continuous_d.
have mp := continuous_real_integrand_measurable (lebesgue_scalar_is_measure R) (lebesgue_scalar_borel_regular R) cont_pos.
have mq := continuous_real_integrand_measurable (lebesgue_scalar_is_measure R) (lebesgue_scalar_borel_regular R) cont_neg.
exact: (@allard_radial_signed_derivative_cumulative a b theta measure_pos radon_pos measure_neg radon_neg
  mp mq (fun x hx => zero_left x (ltW hx)) primitive t lower upper).
Qed.

End AllardRadialDerivativeCumulative.
