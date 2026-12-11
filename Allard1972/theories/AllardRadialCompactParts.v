(** Allard (1972), proof of 5.1(1), p. 445.
    Integrate a compactly supported scalar test
    against a radial Stieltjes measure by parts.
    The other factor is its closed-ray cumulative
    function, so atoms at the interval endpoints
    are handled by the half-open conventions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology normedtype ring.
From Federer Require Import RealMetricBackground ExtendedRealOrderTopology LebesgueScalarMeasure
  MeasureUP MeasureBasic RadonMeasureUP MeasureDensity MeasureIntegralUP MeasureSubsetIntegral
  SummableRealFunctionUP SummableRealArithmetic MeasurableFunctionUP
  RealFiniteDensityIntegral ContinuousRadonDensity ContinuousRealIntegrandMeasurable
  BorelRegularMeasureUP RadonBorelRegularity TopologicalBorel CountableOrderIntervals
  MeasureRestriction MeasureFiniteClosure ScalarPlaneRectangles HalfOpenIntervalAgreement
  PartialFunctionUP PartialZeroExtension RestrictedFunctionMeasurability MeasurableGraphEquivalence
  CumulativeIntegrationByParts CumulativeFunctionPairUP.
From Allard Require Import AllardRadialDerivativeCumulative AllardRadialStieltjesParts.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialCompactParts.
Variables (R : realType) (theta derivative : real_line_metric R -> R).
Local Notation S := (real_line_metric R).
Local Notation lambda := (@lebesgue_scalar_measure R).
Local Notation pos := (fun t => Num.max (derivative t) 0).
Local Notation neg := (fun t => Num.max (-derivative t) 0).
Local Notation positive := (allard_radial_positive_derivative derivative).
Local Notation negative := (allard_radial_negative_derivative derivative).

Local Lemma allard_radial_cumulative_measurable (beta : set S -> \bar R) (a b : R) (g : R -> R) :
  is_measure beta -> is_radon_measure beta -> a <= b ->
  (forall t : R, a <= t -> t <= b -> beta [set x : S | x <= t] = (g t)%:E) ->
  is_measure_measurable_function lambda (real_total_integrand (left_half_open_integrand a b g)).
Proof.
move=> measure_beta radon_beta ordered cumul_g.
have measure_lambda : @is_measure R S lambda := lebesgue_scalar_is_measure R.
pose A : set S := [set x : S | (a <= x) && (x < b)].
pose alpha := measure_restrict lambda A.
have measure_alpha := measure_restrict_is_measure measure_lambda A.
have a_measurable : measure_measurable lambda A.
  exact: (borel_regular_borel_measurable measure_lambda (lebesgue_scalar_borel_regular R)
    (@half_open_interval_borel R a b)).
have alpha_ray t : measure_measurable alpha [set x : S | x < t].
  apply: measure_restrict_measurable.
  apply: (borel_regular_borel_measurable measure_lambda (lebesgue_scalar_borel_regular R)).
  exact: open_borel_set (order_strict_lower_ray_open (t : S)).
have beta_ray t : measure_measurable beta [set x : S | x <= t].
  have -> : [set x : S | x <= t] = ~` [set x : S | t < x].
    apply/seteqP; split=> x /=.
    - by move=> le; apply/negP; rewrite -leNgt.
    - by move=> /negP h; rewrite leNgt.
  apply: measure_measurable_complement.
  exact: (radon_open_measurable radon_beta (order_strict_upper_ray_open (t : S))).
have cumul_f t : a <= t -> t <= b -> alpha [set x : S | x < t] = (t-a)%:E.
  move=> lo hi; rewrite -lebesgue_scalar_half_open_value // /alpha /measure_restrict.
  congr lambda; apply/seteqP; split=> x.
  - by move=> [/andP [ax _] xt]; rewrite /= in_itv /= ax xt.
  - rewrite /A /= !in_itv /= => /andP [ax xt]; split; last exact: xt.
    by rewrite ax (lt_le_trans xt hi).
have [I [J [_ [integral _]]]] := @cumulative_integration_by_parts R alpha beta measure_alpha
  measure_beta a b (fun t => t-a) g alpha_ray beta_ray ordered cumul_f cumul_g.
pose h := real_total_integrand (left_half_open_integrand a b g).
have extension := @restricted_measurable_zero_extension R S (extended_real_line R)
  lambda measure_lambda 0%E A h a_measurable integral.1.
apply: (measurable_function_graph_equivalent _ extension)=> t v.
rewrite partial_function_zero_extension_graph /h !real_total_integrand_graph /left_half_open_integrand.
rewrite /A /=.
case: ifP=> ht.
- split.
  + move=> [[_ eqv]|[outside _]]; first exact: eqv.
    by exfalso; apply: outside.
  + by move=> eqv; left; split.
- split.
  + move=> [[inside _]|[_ ->]]; last by [].
    by discriminate inside.
  + by move=> eqv; right; split; last symmetry.
Qed.

Theorem allard_radial_compact_parts (beta : set S -> \bar R) (a b : R) (g : R -> R) :
  is_measure beta -> is_radon_measure beta -> a <= b ->
  continuous (derivative : S -> S) ->
  (forall t : R, t <= a -> theta t = 0 /\ derivative t = 0) ->
  (forall t : R, b <= t -> theta t = 0 /\ derivative t = 0) ->
  (forall t : R, a <= t -> t <= b ->
    is_measure_subset_integral lambda `[a,t] (real_total_integrand derivative)
      (theta t-theta a)%:E) ->
  (forall t : R, a <= t -> t <= b -> beta [set x : S | x <= t] = (g t)%:E) ->
  exists I J : R,
    [ /\ is_measure_integral beta (real_total_integrand theta) I%:E,
      is_measure_integral lambda (real_total_integrand (fun t : S => g t * derivative t)) J%:E &
      I+J = 0 ].
Proof.
move=> measure_beta radon_beta ordered continuous_d off_left off_right primitive cumul_beta.
have meas_g := allard_radial_cumulative_measurable measure_beta radon_beta ordered cumul_beta.
have measure_lambda : @is_measure R S lambda := lebesgue_scalar_is_measure R.
have [measure_p radon_p measure_n radon_n] := allard_radial_derivative_measures_radon continuous_d.
have d_left t : t <= a -> derivative t = 0 by move=> ht; exact: (off_left t ht).2.
pose p t := fine (positive [set x : S | x < t]).
pose n t := fine (negative [set x : S | x < t]).
have cumul t : a <= t -> t <= b ->
    [ /\ positive [set x : S | x < t] = (p t)%:E,
      negative [set x : S | x < t] = (n t)%:E &
      p t - n t = theta t ].
  move=> lower upper.
  have [u [v [eq_u eq_v eq_diff]]] := @allard_radial_derivative_cumulative R derivative
    a b theta continuous_d d_left primitive t lower upper.
  have pu : p t = u by rewrite /p eq_u.
  have nv : n t = v by rewrite /n eq_v.
  split; [by rewrite pu eq_u | by rewrite nv eq_v |].
  by rewrite pu nv eq_diff (off_left a (lexx a)).1 subr0.
have cumul_p : @is_cumulative_function_pair R positive beta a b p g.
  constructor; last exact: cumul_beta.
  move=> t lo hi.
  change (positive [set x : S | x < t] = (p t)%:E).
  have [at_t _ _] := cumul t lo hi.
  exact at_t.
have cumul_n : @is_cumulative_function_pair R negative beta a b n g.
  constructor; last exact: cumul_beta.
  move=> t lo hi.
  change (negative [set x : S | x < t] = (n t)%:E).
  have [_ at_t _] := cumul t lo hi.
  exact at_t.
have [I [Jp [Jn [integral_I integral_p integral_n identity]]]] :=
  @allard_radial_stieltjes_parts R positive negative beta a b p n g
    measure_p measure_n measure_beta radon_p radon_n radon_beta ordered cumul_p cumul_n.
have identity_I : right_half_open_integrand a b (fun t => p t-n t) = theta.
  apply: funext=> t; rewrite /right_half_open_integrand.
  case: ifP=> [/andP [lo hi] | elsewhere].
  - by have [_ _ at_t] := cumul t (ltW lo) hi.
  - case: (lerP t a)=> h; first by rewrite (off_left t h).1.
    have right : b <= t.
      case: (lerP t b)=> tb; last exact: ltW tb.
      by exfalso; move: elsewhere; rewrite h tb.
    by rewrite (off_right t right).1.
have continuous_pos : continuous (pos : S -> S).
  move=> y; apply: (@continuous_max R S derivative (fun _ => 0) y).
  - exact: continuous_d y.
  - exact: cvg_cst.
have continuous_neg : continuous (neg : S -> S).
  move=> y; apply: (@continuous_max R S (fun x => -derivative x) (fun _ => 0) y).
  - exact: (@cvgN R [the pseudoMetricNormedZmodType R of R^o] S
      (nbhs y) (nbhs_filter y) derivative (derivative y) (continuous_d y)).
  - exact: cvg_cst.
have nonnegative_p x : 0 <= pos x by rewrite le_max lexx orbT.
have nonnegative_n x : 0 <= neg x by rewrite le_max lexx orbT.
pose g_cut := left_half_open_integrand a b g.
have transfer (d : S -> R) (j : R) :
    continuous (d : S -> S) -> (forall x, 0 <= d x) ->
    is_measure_integral (measure_with_density lambda (real_total_integrand d))
      (real_total_integrand g_cut) j%:E ->
    is_measure_integral lambda (real_total_integrand (fun t => g_cut t * d t)) j%:E.
  move=> cont_d nonnegative_d integral_d.
  have h := @real_finite_density_integral_iff R S lambda _ measure_lambda d g_cut
    (measure_with_density_laws lambda _) .
  exact: (h (continuous_real_integrand_measurable measure_lambda (lebesgue_scalar_borel_regular R) cont_d)
    (@continuous_radon_density_nonnegative R S lambda measure_lambda d nonnegative_d)
    meas_g j%:E).1 integral_d.
have product_p := transfer _ _ continuous_pos nonnegative_p integral_p.
have product_n := transfer _ _ continuous_neg nonnegative_n integral_n.
have integral_difference := real_total_integral_subtract measure_lambda product_p product_n.
have identity_difference :
    (fun t : S => g_cut t * pos t - g_cut t * neg t) = (fun t : S => g t * derivative t).
  apply: funext=> t; rewrite -mulrBr.
  have part_diff : pos t-neg t = derivative t.
    change (Num.max (derivative t) 0 - Num.max (-derivative t) 0 = derivative t).
    case: (lerP 0 (derivative t))=> h.
    - have hn : -derivative t <= 0 by rewrite oppr_le0.
      by rewrite ?(max_l h) ?(max_r hn) ?subr0.
    - have hn : 0 <= -derivative t by rewrite oppr_ge0; exact: ltW h.
      by rewrite ?(max_r (ltW h)) ?(max_l hn) ?sub0r ?opprK.
  rewrite part_diff /g_cut /left_half_open_integrand; case: ifP=> // outside.
  have zero : derivative t = 0.
    case: (lerP t a)=> h; first exact: (off_left t h).2.
    have right : b <= t.
      case: (lerP b t)=> // tb.
      by exfalso; move: outside; rewrite (ltW h) tb.
    exact: (off_right t right).2.
  by rewrite zero mul0r mulr0.
exists I, (Jp-Jn); split.
- by move: integral_I; rewrite identity_I.
- by move: integral_difference; rewrite identity_difference.
- have [_ _ at_b] := cumul b ordered (lexx b).
  have [_ _ at_a] := cumul a (lexx a) ordered.
  by rewrite identity at_b at_a (off_left a (lexx a)).1 (off_right b (lexx b)).1 !mul0r subrr.
Qed.

End AllardRadialCompactParts.
