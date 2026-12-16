(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The integral Cauchy inequality with the radial projection
    factor retained in the height. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section IntegralCauchy.
Variable R : realType.

(** Source for [aer_flux_quadratic]: blueprint in:frequency,
    eq:in:normalflux. The scalar inequality remains valid at
    points where a diagonal entry vanishes. *)
Lemma aer_flux_quadratic (a b c t : R) :
  0 <= a -> 0 <= c -> b^+2 <= a*c -> 2*t*b <= t^+2*a+c.
Proof.
move=> a0 c0 small.
case: (eqVneq a 0)=> [eqn|ne].
- have zero : b = 0.
    have sq : b^+2 == 0 by rewrite eq_le sqr_ge0 andbT; move: small; rewrite eqn mul0r.
    by move: sq; rewrite sqrf_eq0=> /eqP.
  by rewrite eqn zero !mulr0 add0r.
have pos : 0 < a by rewrite lt_neqAle eq_sym ne.
rewrite -(ler_pM2l pos).
have diff : a*(t^+2*a+c) - a*(2*t*b) = (a*t-b)^+2 + (a*c-b^+2) by ring.
by rewrite -subr_ge0 diff addr_ge0 ?sqr_ge0 ?subr_ge0.
Qed.

(** Source for [aer_flux_discriminant]: blueprint in:frequency,
    eq:in:normalflux. Recover the sharp product bound after
    integrating the preceding inequality. *)
Lemma aer_flux_discriminant (a b c : R) :
  0 <= a -> (forall t, 2*t*b <= t^+2*a+c) -> b^+2 <= a*c.
Proof.
move=> a0 all.
case: (eqVneq a 0)=> [eqn|ne].
- rewrite eqn mul0r; case: (eqVneq b 0)=> [->|nz]; first by rewrite expr0n.
  have le := all ((c+1)/2/b).
  rewrite eqn mulr0 add0r -mulrA divfK // mulrC divfK ?pnatr_eq0 // in le.
  by lra.
have pos : 0 < a by rewrite lt_neqAle eq_sym ne.
have le := ler_wpM2l a0 (all (b/a)).
have left : a*(2*(b/a)*b) = 2*b^+2.
  by rewrite mulrA mulrCA [a * _]mulrC divfK // expr2 mulrA.
have right : a*((b/a)^+2*a+c) = b^+2 + a*c.
  by rewrite mulrDr mulrCA -expr2 -exprMn divfK.
by rewrite left right in le; lra.
Qed.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ae := (measure_almost_everywhere mu).

(** Source for [aer_real_integral_le_ae]: blueprint in:frequency,
    integration of an estimate on the support. *)
Lemma aer_real_integral_le_ae (f g : X -> R) (a b : R) :
  int f a -> int g b -> ae [set x | f x <= g x] -> a <= b.
Proof.
move=> fi gi le; rewrite -lee_fin.
apply: (measure_integral_monotone mm fi gi).
apply: (measure_almost_everywhere_mono mm _ le)=> x fx.
exists (f x)%:E,(g x)%:E; split; first by apply/real_total_integrand_graph.
by split; [apply/real_total_integrand_graph|rewrite lee_fin].
Qed.

(** Source for [aer_real_integral_nonnegative]: blueprint
    in:new-variables, the signs of height and both energies. *)
Lemma aer_real_integral_nonnegative (f : X -> R) (a : R) :
  int f a -> ae [set x | 0 <= f x] -> 0 <= a.
Proof.
move=> fi pos; rewrite -[leLHS](mul0r a).
apply: (aer_real_integral_le_ae (real_total_integral_scale mm 0 fi) fi).
by apply: (measure_almost_everywhere_mono mm _ pos)=> x hx; rewrite /= mul0r.
Qed.

(** Source for [aer_integral_cauchy]: blueprint in:frequency,
    eq:in:normalflux and eq:in:radialreplacement. All three
    functions have finite signed integrals. *)
Theorem aer_integral_cauchy (f g h : X -> R) (a b c : R) :
  int f a -> int g b -> int h c ->
  ae [set x | 0 <= f x /\ 0 <= h x /\ (g x)^+2 <= f x*h x] ->
  [ /\ 0 <= a, 0 <= c, b^+2 <= a*c & `|b| <= Num.sqrt (a*c) ].
Proof.
move=> fi gi hi pt.
have a0 : 0 <= a.
  apply: (aer_real_integral_nonnegative fi).
  by apply: (measure_almost_everywhere_mono mm _ pt)=> x [].
have c0 : 0 <= c.
  apply: (aer_real_integral_nonnegative hi).
  by apply: (measure_almost_everywhere_mono mm _ pt)=> x [_ []].
have bound : b^+2 <= a*c.
  apply: aer_flux_discriminant a0 _ => t.
  apply: (aer_real_integral_le_ae (real_total_integral_scale mm (2*t) gi)
    (real_total_integral_add mm (real_total_integral_scale mm (t^+2) fi) hi)).
  apply: (measure_almost_everywhere_mono mm _ pt)=> x [fx [hx le]].
  exact: (aer_flux_quadratic t fx hx le).
split=> //.
by rewrite -sqrtr_sqr; exact: ler_wsqrtr bound.
Qed.
End IntegralCauchy.
