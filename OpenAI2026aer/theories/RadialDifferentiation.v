(** OpenAI (2026), Lemma 8.2, blueprint in:frequency.
    The integral of the cut-off is differentiable at every positive
    value of the parameter u = 1/r squared. We integrate a uniform
    remainder estimate against a fixed summable weight. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals ereal topology ring lra.
From Federer Require Import RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurveDerivativeAlgebra RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  FlatPolynomialPositiveDifferential RealExponentialUP RealExponentialSealed
  RealExponentialLaws MeasureUP MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction.
From OpenAI2026aer Require Import RadialKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialDifferentiation.
Variable R : realType.
Local Notation D := (@has_real_curve_derivative R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_derivative_of_quadratic_remainder]: blueprint
    in:frequency. The sign of the increment is unrestricted. *)
Lemma aer_derivative_of_quadratic_remainder (f : R -> R) (u v C r : R) :
  0 < r ->
  (forall z, `|z| < r -> 0 <= f (u+z)-f u-z*v <= C*z^+2) ->
  D f u v.
Proof.
move=> r0 bound eps eps0.
have pos : 0 < `|C|+1 by have := normr_ge0 C; lra.
exists (Num.min r (eps/(`|C|+1))); split; first by rewrite lt_min r0 divr_gt0.
move=> z /andP[z0]; rewrite lt_min=> /andP[small ratio].
have /andP[lo hi] := bound z small.
have nz : z != 0 by move: z0; rewrite normr_gt0.
have eqn : (f (u+z)-f u)/z-v = (f (u+z)-f u-z*v)/z by field.
rewrite eqn normrM normfV (ger0_norm lo) ltr_pdivrMr //.
apply: le_lt_trans hi _.
have step : C*`|z| < eps.
  move: ratio; rewrite ltr_pdivlMr // mulrC.
  by move=> rat; apply: le_lt_trans _ rat; apply: (ler_wpM2r (ltW z0)); have := ler_norm C; lra.
have sq : z^+2 = `|z|*`|z| by rewrite -expr2 -normrX ger0_norm ?sqr_ge0.
by rewrite sq mulrA ltr_pM2r.
Qed.

Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis is_mu : is_measure mu.
Local Notation integral f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_radial_integrals]: blueprint in:new-variables,
    eq:in:variables. The weight f includes all factors which are
    independent of the radius. The rate integral J has positive sign. *)
Record aer_radial_integrals (k : nat) (t f : X -> R) (I J : R -> R) : Prop := {
  aer_radial_exponent : (2 <= k)%N;
  aer_radial_argument : forall x, 0 <= t x;
  aer_radial_weight : forall x, 0 <= f x;
  aer_radial_total : exists M, integral f M;
  aer_radial_moment : forall u, 0 < u ->
    integral (fun x => aer_radial_kernel k u (t x) * f x) (I u);
  aer_radial_derivative_moment : forall u, 0 < u ->
    integral (fun x => aer_radial_rate k u (t x) * f x) (J u)
}.

Variables (k : nat) (t f : X -> R) (I J : R -> R).
Hypothesis moments : aer_radial_integrals k t f I J.

(** Source for [aer_radial_derivative]: blueprint in:frequency.
    The estimate holds on both sides of u with the same constant. *)
Theorem aer_radial_derivative (u : R) : 0 < u -> D I u (-J u).
Proof.
move=> u0.
have [M mass] := aer_radial_total moments.
pose K := (k%:R*(2/u))^+2.
apply: (@aer_derivative_of_quadratic_remainder I u (-J u) (K*M) (u/2)
  (ltac:(by rewrite divr_gt0))).
move=> z small.
have next : 0 < u+z by move: small; rewrite ltr_norml=> /andP[lo _]; lra.
have difference := @real_total_integral_subtract R X mu is_mu _ _ _ _
  (aer_radial_moment moments next) (aer_radial_moment moments u0).
have slope := @real_total_integral_scale R X mu is_mu _ _ z
  (aer_radial_derivative_moment moments u0).
have error := @real_total_integral_add R X mu is_mu _ _ _ _ difference slope.
have zero := @real_total_integral_scale R X mu is_mu _ _ 0 mass.
have high := @real_total_integral_scale R X mu is_mu _ _ (K*z^+2) mass.
have point x := aer_radial_remainder (aer_radial_exponent moments)
  u0 (aer_radial_argument moments x) small.
rewrite mulrN opprK (mulrAC K M).
apply/andP; split.
- rewrite -[leLHS](mul0r M).
  apply: (@real_total_integral_le R X mu is_mu _ _ _ _ zero error)=> x.
  rewrite mul0r (mulrA z) -mulrBl -mulrDl.
  exact: (mulr_ge0 (andP (point x)).1 (aer_radial_weight moments x)).
apply: (@real_total_integral_le R X mu is_mu _ _ _ _ error high)=> x.
rewrite (mulrA z) -mulrBl -mulrDl.
exact: (ler_wpM2r (aer_radial_weight moments x) (andP (point x)).2).
Qed.
(** Source for [aer_radial_integrals_nonnegative]: blueprint
    in:frequency, eq:in:heightfrequency. This applies also at radii
    where the moment vanishes. *)
Lemma aer_radial_integrals_nonnegative (u : R) :
  0 < u -> 0 <= I u /\ 0 <= J u.
Proof.
move=> u0.
have [M mass] := aer_radial_total moments.
have zero := @real_total_integral_scale R X mu is_mu _ _ 0 mass.
have nonneg d x : 0 <= aer_radial_kernel d u (t x).
  by rewrite /aer_radial_kernel exprn_ge0 // le_max lexx.
rewrite -[0](@mul0r _ M); split.
- apply: (@real_total_integral_le R X mu is_mu _ _ _ _ zero (aer_radial_moment moments u0)).
  by move=> x; rewrite mul0r; exact: (mulr_ge0 (nonneg k x) (aer_radial_weight moments x)).
apply: (@real_total_integral_le R X mu is_mu _ _ _ _ zero
  (aer_radial_derivative_moment moments u0))=> x.
rewrite mul0r; apply: mulr_ge0; last exact: (aer_radial_weight moments x).
rewrite /aer_radial_rate; apply: mulr_ge0; last exact: nonneg.
by apply: mulr_ge0; [rewrite ler0n | exact: (aer_radial_argument moments x)].
Qed.

(** Source for [aer_inward_exponential_derivative]: blueprint
    in:frequency. The three parameters in the proof are m, m−2 and 2. *)
Lemma aer_inward_exponential_derivative (p s : R) :
  D (fun x => E (p*x)) s (p*E (p*s)).
Proof.
exact: (real_curve_derivative_compose (scalar_slope_actual_derivative p s)
  (real_curve_derivative_from_differential (real_exponential_coefficient_differential (p*s)))).
Qed.

(** Source for [aer_normalised_moment]: blueprint in:new-variables,
    eq:in:variables. The exponent p gives the factor r to the power −p. *)
Definition aer_normalised_moment (p : R) (F : R -> R) (s : R) :=
  E (p*s) * F (E (2*s)).

(** Source for [aer_moment_outward_derivative]: blueprint in:frequency,
    eq:in:horizontalidentity and eq:in:heightidentity. *)
Definition aer_moment_outward_derivative (p : R) (F G : R -> R) (s : R) :=
  2*E (2*s)*E (p*s)*G (E (2*s)) - p*aer_normalised_moment p F s.

(** Source for [aer_normalised_moment_derivative]: blueprint in:frequency.
    The outward derivative carries the opposite sign in inward time. *)
Theorem aer_normalised_moment_derivative (p s : R) :
  D (aer_normalised_moment p I) s (- aer_moment_outward_derivative p I J s).
Proof.
have dx := aer_inward_exponential_derivative 2 s.
have di := real_curve_derivative_compose dx (aer_radial_derivative
  (real_exponential_positive laws (2*s))).
have prod := real_curve_derivative_product (aer_inward_exponential_derivative p s) di.
have eqn : p*E (p*s)*I (E (2*s)) + E (p*s)*(2*E (2*s) * - J (E (2*s))) =
    - aer_moment_outward_derivative p I J s.
  by rewrite /aer_moment_outward_derivative /aer_normalised_moment; ring.
by rewrite eqn in prod.
Qed.

(** Source for [aer_normalised_moment_lower]: blueprint in:frequency,
    eq:in:heightfrequency. The derivative of the radial cut-off gives a
    nonnegative contribution in the outward direction. *)
Lemma aer_normalised_moment_lower (p s : R) :
  -p * aer_normalised_moment p I s <= aer_moment_outward_derivative p I J s.
Proof.
rewrite /aer_moment_outward_derivative mulNr lerBrDl addrN.
have pos := real_exponential_positive laws (2*s).
apply: mulr_ge0; last exact: (aer_radial_integrals_nonnegative pos).2.
by rewrite !mulr_ge0 ?ler0n ?(ltW (real_exponential_positive laws _)).
Qed.
End RadialDifferentiation.
