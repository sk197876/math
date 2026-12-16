(** OpenAI (2026), Lemma 6.2. A majorant supported on the comparison ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  MeasureRestriction RestrictedIntegralIdentity MeasureSubsetIntegral
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From CalderonZygmund1952 Require Import CellIntegrals.
From OpenAI2026aer Require Import IntegralCauchy MassLinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxMomentTerm.
Variable R : realType.

Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ae := (measure_almost_everywhere mu).

Local Notation pow := (@real_power R).
Local Notation chi := (@CharacteristicFunction.value R X).
Variables (A : set X) (d : X -> R) (p b D c : R).

(** Source for [aer_flux_moment_term]: blueprint eq:pk:moment-dilation.
    On the comparison ball A use the upper bound for
    the entries and the distance function d. *)
Definition aer_flux_moment_term x :=
  c* pow 2 p*(pow b p* chi A x +
    pow D p* aer_restricted_real A (fun y => pow (d y) p) x).

(** Source for [aer_flux_moment_inside]: blueprint eq:pk:moment-dilation. *)
Lemma aer_flux_moment_inside x : A x ->
    aer_flux_moment_term x = c* pow 2 p*(pow b p+pow D p* pow (d x) p).
Proof.
by move=> ax; rewrite /aer_flux_moment_term
  (characteristic_on_set (@CharacteristicFunction.laws R X _) ax) mulr1
  /aer_restricted_real (asboolT ax).
Qed.

(** Source for [aer_flux_moment_sign]: blueprint eq:pk:bad-flux. *)
Lemma aer_flux_moment_sign : 0 <= c -> forall x, 0 <= aer_flux_moment_term x.
Proof.
move=> cn x; case: (pselect (A x))=> ax.
- by rewrite (aer_flux_moment_inside ax) !mulr_ge0 ?addr_ge0 ?mulr_ge0
    ?real_power_nonnegative.
by rewrite /aer_flux_moment_term
  (characteristic_off_set (@CharacteristicFunction.laws R X _) ax)
  /aer_restricted_real (asboolF ax) !mulr0 addr0 mulr0.
Qed.

(** Source for [aer_flux_moment_integral]: blueprint eq:pk:flux-moments.
    Only the p-th moment on the comparison ball enters.
    The second moment controls the multiplier outside. *)
Theorem aer_flux_moment_integral (v w : R) :
    measure_measurable mu A -> mu A = v%:E ->
    is_measure_integral (measure_restrict mu A)
      (real_total_integrand (fun x => pow (d x) p)) w%:E ->
    int aer_flux_moment_term (c* pow 2 p*(pow b p* v+pow D p* w)).
Proof.
move=> ma value ip.
have ic := cz_constant_integral mm (pow b p) ma value.
have ext := (@restricted_integral_zero_extension_iff R X mu mm A _ _ ma).1 ip.
have iq := (@aer_restricted_integral R X A mu (fun x => pow (d x) p) w).1 ext.
exact (real_total_integral_scale mm _ (real_total_integral_add mm ic
  (real_total_integral_scale mm _ iq))).
Qed.
End FluxMomentTerm.
