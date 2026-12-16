(** OpenAI (2026), Lemma 7.2. An integral error on the restricted bundle. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  RealMetricBackground MetricClosedBalls HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP BorelRegularMeasureUP TopologicalBorel MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic RealSubsetIntegralGraph RestrictedIntegralIdentity
  ExtendedRealOrderTopology MeasureSubsetIntegral BorelFunctionUP FiniteDominatedNonnegativeIntegral.
From OpenAI2026aer Require Import MassLevels.
From Federer Require Import MeasureAlmostUP MeasureAlmostBasic SummableRealArithmetic
  RadonMeasureUP RadonSupport MeasureSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureCountPay.
Variables (R : realType) (X : topologicalType) (mu : set X -> \bar R).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

(** Source for [aer_failure_count_pay]: blueprint ce:failed,
    eq:ce:physicalparameters. Integrate both signs of the
    difference on the support. *)
Lemma aer_failure_count_pay f g (a b c M : R) :
    is_measure mu -> is_radon_measure mu -> 0 < c ->
    int f a -> int g b ->
    (forall x, measure_support mu x -> `|f x-g x| <= c) ->
    (mu setT <= M%:E)%E -> `|a-b| <= c* M.
Proof.
move=> mm rm cp fi gi high mass.
have full := radon_support_complement_null mm rm.
have left := real_total_integral_subtract mm fi gi.
have right := real_total_integral_subtract mm gi fi.
rewrite ler_norml; apply/andP; split.
- rewrite -lerNl opprB.
  apply: (@aer_mass_upper_level R X mu mm _ _ c M setT cp right _ (fun _ _ => I) mass).
  apply: (measure_almost_everywhere_mono mm _ full)=> x sx.
  by have bound := @high x sx; rewrite distrC ler_norml in bound; exact (andP bound).2.
apply: (@aer_mass_upper_level R X mu mm _ _ c M setT cp left _ (fun _ _ => I) mass).
apply: (measure_almost_everywhere_mono mm _ full)=> x sx.
by have bound := @high x sx; rewrite ler_norml in bound; exact (andP bound).2.
Qed.
End FailureCountPay.
