(** OpenAI (2026), Lemma 6.2. The tilt with the cutoff. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP
  RealMetricBackground InnerMetric InnerNorm GrassmannAbbreviations EuclideanInnerProduct Hom
  MetricClosedBalls CoveringFamilyUP.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow GaussianKernel GaussianTail ExcessTailWeight ChargeKernel FluxWindowGaussian FluxWindowPeak.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxWindowTest.
Variable R : realType.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Variable m : nat.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation P := (pow (2* pi) (-(m%:R/2))).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Variables (x y : X) (s L : R).
Local Notation V := [the metricType R of X].
Local Notation G t := (@aer_gaussian R V x t m y).
Local Notation r := (mdist x y / s).
Local Notation M := (@aer_flux_window R L).
Local Notation C := ((5:R)*2^+m).
Variables (a f e : R).
Local Notation g t := (a*(f* G t)).
Local Notation tilt := (g s*(1+r^+2)* e).
Hypotheses (sp : 0 < s) (ap : 0 < a) (cf : 0 <= f <= 1) (en : 0 <= e).

(** Source for [aer_flux_tilt_dilation]: blueprint eq:pk:flux-upper. *)
Lemma aer_flux_tilt_dilation :
    tilt <= C*(g (2* s)* e).
Proof.
have pos := mulr_ge0 (ltW ap) (andP cf).1.
have h := ler_wpM2r en (ler_wpM2l pos (@aer_flux_quadratic_dilation R m x y s sp)).
have eqn : tilt = a* f*(G s*(1+r^+2))* e by ring.
have eqn' : C*(g (2* s)* e) = a* f*(C* G (2* s))* e by ring.
by rewrite eqn eqn'.
Qed.

(** Source for [aer_flux_tilt_far]: blueprint eq:pk:flux-lower. *)
Lemma aer_flux_tilt_far :
    0 < L -> 1 <= Lg L -> M* s <= mdist x y ->
    tilt <= C/L^+10*(g (2* s)* e).
Proof.
move=> lp large far.
have pos := mulr_ge0 (ltW ap) (andP cf).1.
have h := ler_wpM2r en (ler_wpM2l pos (@aer_flux_quadratic_far R m x y s L sp lp large far)).
have eqn : tilt = a* f*(G s*(1+r^+2))* e by ring.
have eqn' : C/L^+10*(g (2* s)* e) = a* f*(C/L^+10* G (2* s))* e by ring.
by rewrite eqn eqn'.
Qed.

(** Source for [aer_flux_tilt_peak]: blueprint eq:pk:flux-upper.
    On a cube of side b the constants in the two
    bounds refer to the unscaled volume b to the m. *)
Lemma aer_flux_tilt_peak (b : R) :
    1 <= L -> 0 < b -> b <= 40*(M* s) ->
    C* P*(40* M)^+m <= L ->
    g s <= L/b^+m* a /\ tilt <= L^+3/b^+m*(a* e).
Proof.
move=> l1 bp reach price.
have gp := aer_gaussian_positive x m sp y.
have fg := mulr_ge0 (andP cf).1 (ltW gp).
have cap := @aer_flux_window_peak R m x y s L b sp bp reach price.
have upper : f* G s*(1+r^+2) <= L/b^+m.
  apply: le_trans _ cap.
  apply: (ler_wpM2r (addr_ge0 ler01 (sqr_ge0 _))).
  exact (ler_piMl (ltW gp) (andP cf).2).
split.
- rewrite mulrC; apply: (ler_wpM2r (ltW ap)).
  exact (le_trans (ler_peMr fg (ler_wpDr (sqr_ge0 _) (lexx _))) upper).
have one := ler_weXn2l l1 (isT : (1 <= 3)%N).
rewrite expr1 in one.
have vn : 0 <= (b^+m)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
have full := le_trans upper (ler_wpM2r vn one).
have eqn : tilt = f* G s*(1+r^+2)*(a* e) by ring.
rewrite eqn.
exact (ler_wpM2r (mulr_ge0 (ltW ap) en) full).
Qed.
End FluxWindowTest.
