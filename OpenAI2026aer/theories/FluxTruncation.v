(** OpenAI (2026), Lemma 6.2. The second moment on the excluded set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff RealPowerDivision.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxTruncation.
Variable R : realType.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_flux_truncation]: blueprint eq:pk:bad-flux.
    Split the second moment at the height h. The higher
    moment is used only above h. *)
Lemma aer_flux_truncation (p h z : R) :
    2 < p -> 0 < h -> 0 <= z ->
    z^+2 <= h^+2+(pow h (p-2))^-1* pow z p.
Proof.
move=> p2 hp zn.
have gap : 0 < p-2 by rewrite subr_gt0.
have pos := real_power_strictly_positive (p-2) hp.
case: (leP z h)=> le.
- apply: le_trans (lerXn2r 2 zn (ltW hp) le) _.
  rewrite lerDl; apply: mulr_ge0; last exact: real_power_nonnegative.
  by rewrite invr_ge0; exact (ltW pos).
have zp := lt_trans hp le.
have high := real_power_monotone (ltW hp) (ltW le) gap.
apply: (ler_wpDl (sqr_ge0 h)).
rewrite mulrC ler_pdivlMr //.
have id : pow z p = z^+2* pow z (p-2).
  by rewrite -(real_power_two zn) -real_power_add_exponents_positive // addrC subrK.
by rewrite id; exact (ler_wpM2l (sqr_ge0 z) high).
Qed.

Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ae := (measure_almost_everywhere mu).

(** Source for [aer_flux_excluded_moment]: blueprint
    eq:pk:bad-mass and eq:pk:bad-flux. The two comparison
    functions dominate the Gaussian on the excluded set
    and its product with the higher power, respectively. *)
Theorem aer_flux_excluded_moment (p h : R) (G V q f F : X -> R) (m u v : R) :
    2 < p -> 0 < h ->
    int q m -> int f u -> int F v ->
    ae [set x | [ /\ 0 <= G x, 0 <= V x, G x <= q x,
      G x* pow (V x) p <= f x & F x <= G x*(V x)^+2 ]] ->
    v <= h^+2* m+(pow h (p-2))^-1* u.
Proof.
move=> p2 hp iq ip iv pt.
pose b := (pow h (p-2))^-1.
have bn : 0 <= b by rewrite invr_ge0; exact: real_power_nonnegative.
have bound := real_total_integral_add mm (real_total_integral_scale mm (h^+2) iq)
  (real_total_integral_scale mm b ip).
apply: (aer_real_integral_le_ae mm iv bound).
apply: (measure_almost_everywhere_mono mm _ pt)=> x [gn zn qx fx cap].
have price := ler_wpM2l gn (aer_flux_truncation p2 hp zn).
apply: le_trans (le_trans cap price) _.
rewrite mulrDr [G x* h^+2]mulrC [G x*(_*_)]mulrCA.
exact (lerD (ler_wpM2l (sqr_ge0 h) qx) (ler_wpM2l bn fx)).
Qed.
End FluxTruncation.
