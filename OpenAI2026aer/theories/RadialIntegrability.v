(** OpenAI (2026), Lemma 8.2, blueprint in:new-variables.
    Measurability of the squared base distance and summability of
    the fixed weight suffice for all the radial moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  FlatPolynomialPositiveDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import RadialKernel RadialDifferentiation RadialWeights.
From Federer Require Import FlatExponentialPowerBound MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialZeroExtension PartialExtendedOrderLoci MeasureRestriction
  MeasureIntegralComparison RestrictedIntegralIdentity.

From mathcomp Require Import normedtype.
From Federer Require Import RealMetricBackground MeasurableFunctionUP PartialFunctionBasic
  TotalScalarMeasurability MeasurableRealEmbedding MeasurableGraphEquivalence
  PartialAbsolutePartsGraph MeasureAbsoluteSummability RealTotalMeasurabilityProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialIntegrability.
Variables (R : realType) (X : choiceType).
Local Notation line := (real_line_metric R).
Variable mu : set X -> \bar R.
Hypothesis is_mu : is_measure mu.
Local Notation measurable f :=
  (is_measure_measurable_function mu (partial_function_total (f : X -> line))).
Local Notation integral f a :=
  (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_real_product_measurable]: blueprint in:new-variables.
    We use the product of two finite measurable functions in the
    sense of Federer (1969), 2.3.2, pp. 73–74. *)
Lemma aer_real_product_measurable (t f : X -> R) :
  measurable t -> measurable f -> measurable (fun x => t x*f x).
Proof.
move=> mt mf.
apply: (@total_scalar_real_measurable R X mu is_mu).
apply: (@total_scalar_continuous_binary_operation R X mu is_mu t f
  (fun p => p.1 * p.2) _ (real_total_scalar_measurable is_mu mt)
    (real_total_scalar_measurable is_mu mf)).
change (continuous (fun p : R^o * R^o => p.1 * p.2)).
by move=> p; apply: cvgM; [exact: cvg_fst | exact: cvg_snd].
Qed.

(** Source for [aer_summable_by_comparison]: blueprint in:new-variables.
    Apply Federer (1969), 2.4.4, p. 82, to the absolute value. *)
Lemma aer_summable_by_comparison (f g : X -> R) :
  measurable f -> summable_real_functions mu g ->
  (forall x, `|f x| <= g x) -> summable_real_functions mu f.
Proof.
move=> mf sumg le.
have meas : is_measure_measurable_function mu (real_total_integrand f).
  apply: (measurable_function_graph_equivalent _ (measurable_total_real_embedding is_mu mf)).
  by move=> x y; rewrite real_total_integrand_graph.
apply: (measure_dominated_summable is_mu meas sumg _).1.
apply: (@measure_almost_everywhere_mono R X mu is_mu _ _ _
  (measure_almost_everywhere_true is_mu))=> x _.
exists `|f x|%:E, (g x)%:E; split.
- exists (f x)%:E; split; first by apply/real_total_integrand_graph.
  by rewrite abse_EFin.
split; first by apply/real_total_integrand_graph.
by rewrite lee_fin le.
Qed.

(** Source for [aer_bounded_radial_factor]: blueprint in:new-variables.
    A bounded continuous radial multiplier preserves summability of
    a nonnegative function. It suffices to bound the multiplier on
    the nonnegative half-line. *)
Lemma aer_bounded_radial_factor (t f : X -> R) (F : R -> R) (B : R) :
  (forall x, 0 <= t x) -> measurable t ->
  (forall x, 0 <= f x) -> summable_real_functions mu f ->
  continuous (F : line -> line) -> (forall y, 0 <= y -> `|F y| <= B) ->
  summable_real_functions mu (fun x => F (t x)*f x).
Proof.
move=> t0 mt f0 [M mass] cont bound.
have meas : measurable (fun x => F (t x)).
  apply: (@total_scalar_real_measurable R X mu is_mu).
  exact: (@total_scalar_continuous_operation R X mu is_mu t F cont
    (real_total_scalar_measurable is_mu mt)).
have mf := @real_total_measurability_projection R X mu is_mu f mass.1.
have high := @real_total_integral_scale R X mu is_mu _ _ B mass.
have sum : summable_real_functions mu (fun x => B*f x) by exists (B*M).
apply: (aer_summable_by_comparison (aer_real_product_measurable meas mf) sum).
by move=> x; rewrite normrM (ger0_norm (f0 x)); exact: (ler_wpM2r (f0 x) (bound _ (t0 x))).
Qed.

(** Source for [aer_radial_kernel_continuous]: blueprint in:new-variables.
    Continuity includes the boundary t u = 1. *)
Lemma aer_radial_kernel_continuous (k : nat) (u : R) :
  continuous (aer_radial_kernel k u : line -> line).
Proof.
change (continuous (fun y : R^o => (Num.max 0 (1-y*u))^+k)).
elim: k => [|k ih] y.
- exact: cvg_cst.
rewrite (funext (fun z : R^o => exprS (Num.max 0 (1-z*u)) k)).
apply: cvgM; last exact: ih.
apply: (@continuous_max R [the topologicalType of R^o] (fun _ => 0) (fun v => 1-v*u) y);
  first exact: cvg_cst.
apply: cvgB; first exact: cvg_cst.
by apply: cvgM; [exact: cvg_id | exact: cvg_cst].
Qed.

(** Source for [aer_radial_rate_continuous]: blueprint in:frequency.
    The scalar rate is a continuous function of the squared distance. *)
Lemma aer_radial_rate_continuous (k : nat) (u : R) :
  continuous (aer_radial_rate k u : line -> line).
Proof.
change (continuous (fun y : R^o => k%:R*y*aer_radial_kernel k.-1 u y)).
move=> y; apply: cvgM; last exact: aer_radial_kernel_continuous.
by apply: cvgM; [exact: cvg_cst | exact: cvg_id].
Qed.
(** Source for [aer_radial_integrals_exist]: blueprint in:new-variables,
    eq:in:variables and in:frequency. For fixed u the rate is bounded
    by k/u, since it vanishes when t u is at least one. *)
Theorem aer_radial_integrals_exist (t f : X -> R) (k : nat) :
  (2 <= k)%N -> (forall x, 0 <= t x) -> measurable t ->
  (forall x, 0 <= f x) -> summable_real_functions mu f ->
  exists I J, aer_radial_integrals mu k t f I J.
Proof.
move=> k2 t0 mt f0 sf.
have bound n (u y : R) : 0 < u -> 0 <= y -> 0 <= aer_radial_kernel n u y <= 1.
  move=> u0 y0.
  have lo : 0 <= Num.max 0 (1-y*u) by rewrite le_max lexx.
  have hi : Num.max 0 (1-y*u) <= 1 by rewrite ge_max ler01 /=; nra.
  by rewrite /aer_radial_kernel exprn_ge0 // exprn_ile1.
have pick u : exists a, 0 < u -> integral (fun x => aer_radial_kernel k u (t x)*f x) a.
  case: (ltP 0 u)=> u0; last by exists 0.
  have high y : 0 <= y -> `|aer_radial_kernel k u y| <= 1.
    by move=> y0; have /andP[lo hi] := bound k u y u0 y0; rewrite (ger0_norm lo).
  have [a ha] := aer_bounded_radial_factor t0 mt f0 sf
    (@aer_radial_kernel_continuous k u) high.
  by exists a.
have pick' u : exists b, 0 < u -> integral (fun x => aer_radial_rate k u (t x)*f x) b.
  case: (ltP 0 u)=> u0; last by exists 0.
  have high y : 0 <= y -> `|aer_radial_rate k u y| <= k%:R/u.
    move=> y0; have /andP[lo hi] := bound k.-1 u y u0 y0.
    have pos : 0 <= (k%:R:R) by rewrite ler0n.
    rewrite /aer_radial_rate (ger0_norm (mulr_ge0 (mulr_ge0 pos y0) lo)).
    case: (leP y u^-1)=> small.
    - have step := ler_pM (mulr_ge0 pos y0) lo (ler_wpM2l pos small) hi.
      by rewrite mulr1 in step.
    have large : 1-y*u <= 0.
      rewrite subr_le0 -ler_pdivrMr // mul1r; exact: ltW.
    have power : (0 < k.-1)%N by move: k2; case: (k)=> [|[|j]].
    by rewrite /aer_radial_kernel (max_l large) expr0n (negbTE (lt0n_neq0 power))
      /= mulr0 (divr_ge0 pos (ltW u0)).
  have [b hb] := aer_bounded_radial_factor t0 mt f0 sf
    (@aer_radial_rate_continuous k u) high.
  by exists b.
have [I first] := choice pick.
have [J second] := choice pick'.
by exists I, J; constructor.
Qed.
End RadialIntegrability.
