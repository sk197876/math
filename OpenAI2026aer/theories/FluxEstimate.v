(** OpenAI (2026), Lemma 6.2. The density estimates from the flux and the moments. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  ring lra.
From Federer Require Import NonnegativeSum MeasureUP MeasureBasic
  MeasureIndexedCover MeasureCountableAdditivity MeasureScaleIntegral
  MeasureSplit MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralComparison
  PartialFunctionUP PartialExtendedOrderLoci SummableRealFunctionUP
  SummableRealArithmetic StieltjesDistributionFunction RealExponentialUP
  RealExponentialSealed RealExponentialLaws FlatExponentialPowerBound RealPower.
From OpenAI2026aer Require Import PackingForest PackingDensities
  FluxDescendants FluxControlled FluxHighMass FluxCube.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxEstimate.
Variables (X : choiceType) (J : countType).
Variables (Q : J -> set X) (depth : J -> nat).

Hypothesis forest : aer_packing_forest Q depth.
Variable R : realType.
Local Notation measure := (set X -> \bar R).
Local Notation fstQ := (@aer_packing_first X J Q depth).
Local Notation region A := (\bigcup_(i in A) Q i).
Variables (A : set J) (d : J -> R).
Variables (mu vol N : measure).
Hypothesis dens : @aer_packing_densities X J Q R A d mu vol.
Local Notation high i b := (region (@aer_flux_dense X J Q R A d i b)).
Local Notation rest i b := (Q i `\` high i b).
Local Notation controlled := (@aer_flux_controlled X J Q R A d mu).
Variable Z : choiceType.
Variable sigma : set Z -> \bar R.
Hypothesis ms : is_measure sigma.
Local Notation int f a := (is_measure_integral sigma (real_total_integrand f) a%:E).
Local Notation ae := (measure_almost_everywhere sigma).
Local Notation pow := (@real_power R).

(** Source for [aer_flux_estimate]: blueprint pk:reverse,
    eq:pk:flux-lower through eq:pk:bad-flux. The Gaussian
    weight in q is estimated by L divided by the volume
    of the cube. P is a bound for the higher moment on
    that cube. T bounds the tilt beyond the cube. The
    integral of W only counts tilt and may be smaller
    than the full energy on the remaining subset. *)
Theorem aer_flux_estimate (i : J) (L z p V0 g b w0 : R) (j k : nat)
    (G V q P T W U F C : Z -> R) (u f v w t : R) :
    A i -> 16 <= L -> 2 < p -> 0 < z -> 0 < V0 ->
    (k+10)%:R <= (p-2)* j%:R ->
    b = L^+(j+j+10+4+2)* z^+2 ->
    z^+2 <= (L^+(j+j+10+4+2))^-1 ->
    (forall H, H `<=` Q i -> (N H <= L%:E* vol H + mu H)%E) ->
    mu (Q i) = (d i* V0)%:E -> d i <= L^+2* z^+2 ->
    (g%:E <= mu (rest i b))%E -> N (high i b) = w0%:E ->
    u <= L^+2* z^+2 -> z^+2/L <= f -> v <= L* z^+2 ->
    w <= L^+k* pow z p -> t <= z^+2/L^+8 ->
    int U u -> int F f -> int C v -> int q (L/V0* w0) -> int P w -> int T t -> int W g ->
    ae [set x | [ /\ 0 <= U x, 0 <= C x, (F x)^+2 <= U x* C x,
      0 <= q x /\ 0 <= P x /\ 0 <= T x /\ 0 <= W x &
      [ /\ 0 <= G x, 0 <= V x, G x <= q x, G x* pow (V x) p <= P x &
        U x <= G x*(V x)^+2 ] \/ C x <= T x \/ C x <= (L^+3/V0)* W x ]] ->
    controlled i (z^+2) b L.
Proof.
move=> ai size p2 zp vp rate eqn tiny order mass upper good value
  ub low vb moment tail iu iF ic iq iw it ig pt.
have cap := ler_wpM2r (ltW vp) upper.
have l2 : 2 <= L := le_trans (ltac:(by rewrite ler_nat) : (2:R) <= 16) size.
rewrite eqn in value.
have small := @aer_flux_high_mass X J Q depth forest R A d mu vol N dens
  i L (z^+2) V0 w0 (d i* V0) (j+j+10)%N
  l2 (exprn_gt0 2 zp) vp tiny mass cap order value.
have [big part] := @aer_flux_cube R Z sigma ms L z p V0 (d i* V0) g j k
  G V q P T W U F C u f v (L/V0* w0) w t size p2 zp vp rate cap ub low vb
  small moment tail iu iF ic iq iw it ig pt.
exact (@aer_flux_controlled_mass X J Q R A d mu vol dens
  i L (z^+2) b V0 g ai vp mass good upper big part).
Qed.
End FluxEstimate.
