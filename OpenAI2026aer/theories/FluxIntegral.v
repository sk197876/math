(** OpenAI (2026), Lemma 6.2. Estimate on the two parts of the cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import IntegralCauchy FluxYoung.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxIntegral.
Variable R : realType.

Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ae := (measure_almost_everywhere mu).

(** Source for [aer_flux_on_two_regions]: blueprint eq:pk:flux-lower,
    eq:pk:flux-moments and eq:pk:bad-flux. A and C are the
    two quadratic terms. B bounds the first on the excluded
    cubes. D bounds the second on the complement. *)
Theorem aer_flux_on_two_regions (A F C B D : X -> R) (u f v w z a b : R) :
    0 < a -> 0 < b ->
    int A u -> int F f -> int C v -> int B w -> int D z ->
    ae [set x | [ /\ 0 <= A x, 0 <= C x, (F x)^+2 <= A x* C x,
      0 <= B x & 0 <= D x /\ (A x <= B x \/ C x <= D x) ]] ->
    f <= (4* b)^-1* u+(4* a)^-1* v+a* w+b* z.
Proof.
move=> ap bp ia ff ic ib id pt.
have i1 := real_total_integral_scale mm (4* b)^-1 ia.
have i2 := real_total_integral_scale mm (4* a)^-1 ic.
have i3 := real_total_integral_scale mm a ib.
have i4 := real_total_integral_scale mm b id.
have total := real_total_integral_add mm (real_total_integral_add mm
  (real_total_integral_add mm i1 i2) i3) i4.
apply: (aer_real_integral_le_ae mm ff total).
apply: (measure_almost_everywhere_mono mm _ pt)=> x [an cn sq bn [dn side]].
exact (aer_flux_two_regions ap bp an cn sq bn dn side).
Qed.
End FluxIntegral.
