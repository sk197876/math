(** OpenAI (2026), Proposition 8.3, blueprint in:bootstrap.
    The integral of the normalised radial energy is bounded by the
    increment of a nondecreasing function of the radius. We use the
    upper integral so the argument needs no measurability premise. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives PuncturedRealLinearLimits
  ScalarAbsoluteValueCurve RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  InwardErrors InwardPointwise InwardBootstrap InwardDoubling InwardRadii.
From mathcomp Require Import ereal.
From Federer Require Import RealMetricBackground CurveVariationUP CurveArcLength
  StieltjesImageMeasures StieltjesMonotone RealBVDerivativeIntegral
  RealCurveDerivativeIntegrands LocalRealDerivativeAgreement ExtendedRealOrderTopology
  LebesgueScalarMeasure MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness MeasureSubsetIntegral
  MeasureUpperIntegralMonotone PartialFunctionUP PartialExtendedOrderLoci PartialZeroExtension
  SummableRealFunctionUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardIntegral.
Variable R : realType.
Local Notation D := (@has_real_curve_derivative R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation mu := (@lebesgue_scalar_measure R).

(** Source for [aer_integrate_derivative_bound]: blueprint in:bootstrap,
    eq:in:integralenergy. Extend G by constants and use the estimate for
    the integral of the absolute derivative in Federer (1969), 2.9.19,
    pp. 164–165. The endpoints have Lebesgue measure zero. *)
Lemma aer_integrate_derivative_bound (G f : R -> R) (u r : R) :
  u <= r ->
  (forall x, u <= x <= r -> exists d, D G x d /\ 0 <= f x <= d) ->
  (measure_subset_upper_integral mu `[u,r] (real_total_integrand f)
    <= (G r-G u)%:E)%E.
Proof.
move=> ur bound.
pose q := fun x => Num.max u (Num.min x r).
pose g := fun x => G (q x).
have q1 x : u <= q x by rewrite /q le_max lexx.
have q2 x : q x <= r by rewrite /q ge_max ur ge_min lexx orbT.
have agree x : u <= x -> x <= r -> G x = g x.
  by move=> ux xr; rewrite /g /q (min_l xr) (max_r ux).
have mono x y : x <= y -> g x <= g y.
  move=> xy.
  have qxy : q x <= q y by rewrite /q ge_max le_max lexx le_max !le_min !ge_min xy lexx !orbT.
  have diff : 0*(q y-q x) <= G (q y)-G (q x).
    apply: (@aer_lower_slope R G (q x) (q y) 0 qxy)=> z /andP[xz zy].
    have [d [dz /andP[f0 le]]] := bound z
      (andb_true_intro (conj (le_trans (q1 _) xz) (le_trans zy (q2 _)))).
    by exists d; split=> //; exact: le_trans f0 le.
  by rewrite mul0r subr_ge0 in diff.
have BV := @monotone_locally_finite_variation R g mono.
have [plus [minus pair]] := @induced_measure_pair_exists R g BV.
have [I [_ [value var]]] := @real_bv_absolute_derivative_interval_integral
  R g plus minus u r BV pair ur.
rewrite (@monotone_curve_variation_eq R g mono u r ur)
  -(agree r ur (lexx _)) -(agree u (lexx _) ur) in var.
apply: le_trans _ var.
have hm := lebesgue_scalar_is_measure R.
rewrite -(measure_upper_integral_unique
  (measure_upper_integral_specification _ _) value.2.1).
apply: (measure_upper_integral_monotone hm).
have off : measure_almost_everywhere mu (~` ([set u] `|` [set r])).
  rewrite /measure_almost_everywhere setCK.
  by apply: (measure_null_union hm); rewrite lebesgue_scalar_singleton.
apply: (@measure_almost_everywhere_mono R _ mu hm _ _ _ off)=> x hx.
case: (pselect (x \in `[u,r]))=> xr.
- have /andP[ux xr'] : u <= x <= r by move: xr; rewrite in_itv.
  have xu : u < x by rewrite lt_neqAle ux andbT; apply/eqP=> eq; apply: hx; left.
  have rx : x < r by rewrite lt_neqAle xr' andbT; apply/eqP=> eq; apply: hx; right.
  have [d [dx /andP[f0 le]]] := bound x (andb_true_intro (conj ux xr')).
  have dg := (@real_derivative_segment_interior_agreement R G g u r x d agree xu rx).1 dx.
  exists (f x)%:E, `|d|%:E; split.
  + apply/partial_function_zero_extension_graph; left; split=> //; by apply/real_total_integrand_graph.
  split; last by rewrite lee_fin (ger0_norm (le_trans f0 le)).
  apply/partial_function_zero_extension_graph; left; split=> //.
  by apply/real_curve_absolute_derivative_integrand_graph; exists d.
exists 0%E, 0%E; split; last split=> //;
  by apply/partial_function_zero_extension_graph; right.
Qed.
(** Source for [aer_negative_log_derivative]: blueprint in:bootstrap,
    the change of variables s = -log r. *)
Lemma aer_negative_log_derivative (x : R) :
  0 < x -> D (fun r => -L r) x (- x^-1).
Proof.
move=> x0.
have id : D (fun t => t) x 1.
  have linear := scalar_slope_actual_derivative 1 x.
  by rewrite (funext (fun t : R => mul1r t)) in linear.
have log := aer_logarithmic_derivative id x0.
have negative := real_curve_derivative_scale (-1) log.
by rewrite (funext (fun t : R => mulN1r (L t))) mulN1r mul1r in negative.
Qed.

Variables m C c a : R.
Variables A H N w v h eta : R -> R.
Local Notation P := (fun s => A s/H s).
Local Notation dP := (fun s => P s*h s-v s).
Hypothesis inward : aer_inward_estimates m C c a A H N w v h eta.

(** Source for [aer_inward_integral]: blueprint in:bootstrap,
    eq:in:doubling. When s = -log x, the derivative of
    2(P(s) - F s) with respect to x is at least w(s) squared / x.
    F is the constant in eq:in:integralenergy. *)
Theorem aer_inward_integral :
  exists r0 : R, 0 < r0 /\ forall l : R, 0 < l < 1 ->
    exists U : R, 0 < U /\ forall r, 0 < r <= r0 ->
    (measure_subset_upper_integral mu `[(l*r)%R,r]
      (real_total_integrand (fun x => ((w (-L x))^+2 / x)%R)) <= U%:E)%E.
Proof.
have [b [B [ab [B1 bounds]]]] := aer_inward_energy_bound inward.
pose F := aer_energy_constant m B.
pose G := fun x => 2 * (P (-L x) - F*(-L x)).
exists (E (-b)); split; first exact: real_exponential_positive laws _.
move=> l /andP[l0 l1].
have M0 := aer_inward_dimension inward.
have F0 : 0 <= F.
  rewrite /F /aer_energy_constant; apply: addr_ge0; last by rewrite ler0n.
  apply: addr_ge0; first exact: sqr_ge0.
  by rewrite mulr_ge0; lra.
have log0 : 0 <= - L l.
  by rewrite oppr_ge0 -(@real_logarithm_one R) real_logarithm_order ?ltW.
exists (2*(F*(-L l)+2*B)); split; first by have := mulr_ge0 F0 log0; lra.
move=> r /andP[r0 small].
have sub : l*r <= r by rewrite -[leRHS]mul1r ler_wpM2r ?ltW.
have lr0 := mulr_gt0 l0 r0.
have low := le_trans sub small.
have high := small.
rewrite (aer_inward_radius _ lr0) in low.
rewrite (aer_inward_radius _ r0) in high.
have [lo _ _ _] := bounds _ low.
have [hi _ _ _] := bounds _ high.
have value : G r-G (l*r) <= 2*(F*(-L l)+2*B).
  move: lo hi; rewrite !ler_norml /G (aer_inward_radius_shift r0 l0).
  by move=> /andP[lo _] /andP[_ hi]; lra.
have bound : ((G r-G (l*r))%R%:E <= (2*(F*(-L l)+2*B))%R%:E)%E by rewrite lee_fin.
apply: le_trans _ bound.
apply: (aer_integrate_derivative_bound sub).
move=> x /andP[lx xr]; have x0 := lt_le_trans lr0 lx.
have bx : b <= -L x by rewrite -(aer_inward_radius _ x0); exact: le_trans xr small.
have [_ energy _ _] := bounds _ bx.
have deriv := aer_inward_quotient_derivative inward (le_trans ab bx).
have step := has_real_curve_derivative_subtract deriv (scalar_slope_actual_derivative F (-L x)).
have scaled := real_curve_derivative_scale 2 step.
exists (-x^-1 * (2*(dP (-L x)-F))); split.
- exact: (real_curve_derivative_compose (aer_negative_log_derivative x0) scaled).
apply/andP; split; first by rewrite divr_ge0 ?sqr_ge0 ?ltW.
by rewrite mulNr -mulrN (mulrC x^-1) ler_pM2r ?invr_gt0 // /F; lra.
Qed.
End InwardIntegral.
