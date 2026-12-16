(** OpenAI (2026), Lemma 6.2. The radius of the witness ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxWindow.
Variable R : realType.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_flux_window]: blueprint eq:pk:cube-range
    and eq:pk:flux-lower. The multiple of the radius in
    the cube estimate is fixed by the required decay of
    the quadratic tail of the Gaussian. *)
Definition aer_flux_window (L : R) := Num.sqrt (80* Lg L).

(** Source for [aer_flux_window_size]: blueprint pk:reverse.
    The tenth power pays for the tail estimate as well
    as the change of scale by a factor of two. *)
Lemma aer_flux_window_size (L : R) : 0 < L -> 1 <= Lg L ->
    let M := aer_flux_window L in
    [ /\ 1 <= M, M^+2 = 80* Lg L & E (-(M^+2/8)) = (L^+10)^-1 ].
Proof.
move=> lp large M.
have one : 1 <= 80* Lg L by lra.
have sq : M^+2 = 80* Lg L by rewrite /M /aer_flux_window sqr_sqrtr //; lra.
split=> //.
- by have := ler_wsqrtr one; rewrite sqrtr1.
rewrite sq real_exponential_negative_inverse.
by rewrite -{2}(real_exponential_logarithm laws lp)
  -real_exponential_natural_multiple; congr ((E _) ^-1); field.
Qed.

(** Source for [aer_flux_window_power]: blueprint
    eq:pk:moment-dilation. A single bound on the logarithm
    absorbs any one prescribed power of the radius. *)
Lemma aer_flux_window_power (L A : R) (n : nat) :
    0 < L -> 0 < A -> (0 < n)%N -> 1 <= Lg L ->
    80*(n%:R* A)^+2 <= Lg L ->
    (A* aer_flux_window L)^+n <= L.
Proof.
move=> lp ap np large bound.
have ni : 0 < (n%:R:R) by rewrite ltr0n.
have ln : 0 <= Lg L by lra.
have [big eqn _] := aer_flux_window_size lp large.
have mn := le_trans ler01 big.
have prod := mulr_ge0 (ltW ap) mn.
have step : A* aer_flux_window L <= Lg L / n%:R.
  rewrite ler_pdivlMr // mulrC mulrA.
  have an := mulr_ge0 (ltW ni) (ltW ap).
  rewrite -(ler_sqr (mulr_ge0 an mn) ln) exprMn eqn.
  by rewrite mulrA [(_^+2)*80]mulrC [leRHS]expr2; exact (ler_wpM2r ln bound).
apply: (le_trans (lerXn2r n prod (le_trans prod step) step)).
by have := @real_exponential_power_lower R n (Lg L) np ln; rewrite (real_exponential_logarithm laws lp).
Qed.
End FluxWindow.
