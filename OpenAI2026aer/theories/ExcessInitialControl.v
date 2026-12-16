(** OpenAI (2026), Section 5.4. The initial moment on two regions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  MeasureRestriction.
From OpenAI2026aer Require Import IntegralCauchy FluxMultiplier FluxMomentTerm FluxMomentPrice
  NormalList.

From OpenAI2026aer Require Import RealIntegrals FluxExponent FluxMoment FluxMomentRoot
  ConfigurationSupport ExcessWells.
From Federer Require Import InnerNormInequalities RealPowerSuccessor RealPowerContinuity
  RealPowerNaturalHausdorff RealPowerDivision.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessInitialControl.
Variable R : realType.
Local Notation pow := (@real_power R).

Variables (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_excess_initial_control]: blueprint ex:initialization
    and eq:ex:rough-height. On the enlarged ball split the
    square at the threshold z. Outside the ball use the
    Gaussian tail without the height estimate. *)
Theorem aer_excess_initial_control (A : set X) (G H P M F : X -> R)
    (z p B a b c u : R) :
    0 < z -> 2 < p -> int G a -> int H b -> int P c ->
    int (fun x => G x*F x) u ->
    (forall x, 0 <= G x) -> (forall x, 0 <= H x) -> (forall x, 0 <= P x) ->
    (forall x, A x ->
      [ /\ 0 <= M x, F x <= (M x)^+2 & G x*pow (M x) p <= P x ]) ->
    (forall x, ~ A x -> G x*F x <= H x) ->
    c <= B*pow z p ->
    u <= (a+B)*z^+2+b.
Proof.
move=> zp pp ig ih ip iu gn hn pn inside outside price.
pose D := pow z (p-2).
have pos : 0 < D := real_power_strictly_positive _ zp.
have nn : 0 <= D^-1 by rewrite invr_ge0 (ltW pos).
have bound := real_total_integral_add mm (real_total_integral_add mm
  (real_total_integral_scale mm (z^+2) ig)
  (real_total_integral_scale mm D^-1 ip)) ih.
have cmp : u <= z^+2*a+D^-1*c+b.
  apply: (real_total_integral_le mm iu bound)=> x.
  have first := mulr_ge0 (sqr_ge0 z) (gn x).
  have second := mulr_ge0 nn (pn x).
  case: (pselect (A x))=> ax; last by apply: (le_trans (outside _ ax)); rewrite lerDr;
    exact (addr_ge0 first second).
  have [mn ok cap] := inside _ ax.
  apply: (le_trans (ler_wpM2l (gn x) ok)).
  have tail : z^+2*G x+D^-1*P x <= z^+2*G x+D^-1*P x+H x by rewrite lerDl.
  apply: (le_trans _ tail).
  rewrite mulrC.
  case: (lerP (M x) z)=> small.
  - apply: (le_trans (ler_wpM2r (gn x) (lerXn2r 2 mn (ltW zp) small))).
    by rewrite lerDl.
  have lower : D^-1*P x <= z^+2*G x+D^-1*P x by rewrite lerDr.
  apply: (le_trans _ lower).
  rewrite [D^-1*_]mulrC ler_pdivlMr //.
  apply: (le_trans _ cap).
  rewrite (aer_flux_moment_factor p (lt_trans zp small)) [G x*_]mulrA
    [G x*_]mulrC.
  have dp : 0 < p-2 by rewrite subr_gt0.
  have step : D <= pow (M x) (p-2) := real_power_monotone (ltW zp) (ltW small) dp.
  exact (ler_wpM2l (mulr_ge0 (sqr_ge0 _) (gn _)) step).
apply: (le_trans cmp); rewrite lerD2r mulrDl [z^+2*a]mulrC lerD2l.
by rewrite mulrC ler_pdivrMr // -mulrA -[z^+2*D](aer_flux_moment_factor p zp).
Qed.
End ExcessInitialControl.
