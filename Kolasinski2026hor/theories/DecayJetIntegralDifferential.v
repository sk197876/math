(** Kolasiński, Lemma 10.5, equation (jc:Bbounds).
    A uniform remainder estimate for the differentiated
    integrand passes to the integral over the unit interval. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP Hom
  MeasureUP MeasureAlmostUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureVectorIntegralUP
  PartialFunctionBasic SummableRealFunctionUP FiniteMeasureBoundedNorm
  TotalVectorIntegralArithmetic TotalVectorIntegralAlmostDominatedNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetIntegralDifferential.
Variables (R : realType) (X Y : lmodType R) (T : choiceType).
Variables (NX : X -> R) (NY : Y -> R) (hNY : is_real_norm NY).
Variables (mu : set T -> \bar R) (U : set X) (x : X).
Variables (P : X -> T -> Y) (DP : T -> Hom X Y) (B : X -> Y) (DB : Hom X Y).
Local Notation V := (real_norm_metric_space hNY).
Local Notation integral f y := (is_measure_vector_integral mu (partial_function_total (fun t : T => (f t : V))) y).

Theorem mk2_10_5_average_differential (C : R) :
  is_measure mu -> mu setT=(1:R)%:E -> U x -> norm_domain_interior NX U x -> 0 <= C ->
  (forall z, U z -> integral (P z) (B z)) ->
  (forall h, integral (fun t => DP t h) (DB h)) ->
  (forall h, measure_almost_everywhere mu [set t | NY (DP t h) <= C*NX h]) ->
  (forall e, 0 < e -> exists d, 0 < d /\ forall h, U (x+h) -> NX h < d ->
    measure_almost_everywhere mu [set t | NY (P (x+h) t-P x t-DP t h) <= e*NX h]) ->
  has_norm_differential NX NY U B x DB.
Proof.
move=> measure_mu mass Ux interior C0 average derivative bounded remainder.
have constant a : is_measure_integral mu (real_total_integrand (fun _ : T => a)) a%:E.
  have h := @finite_measure_constant_integral R T mu measure_mu 1 a mass.
  rewrite mulr1 in h.
  by apply: (measure_integral_graph_equivalent _ h)=> t v; rewrite real_total_integrand_graph.
constructor; first exact interior.
- exists C; split=> // h.
  exact: (@total_vector_integral_almost_dominated_norm R T Y NY hNY mu measure_mu
    (fun t => DP t h) (DB h) (fun _ => C*NX h) (C*NX h)
    (derivative h) (constant _) (bounded h)).
move=> e e0.
have [d [d0 local]] := remainder e e0.
exists d; split=> // h Uh hd.
have first_difference := @total_vector_integral_subtract R T Y NY hNY mu measure_mu _ _ _ _
  (average (x+h) Uh) (average x Ux).
have residual := @total_vector_integral_subtract R T Y NY hNY mu measure_mu _ _ _ _
  first_difference (derivative h).
exact: (@total_vector_integral_almost_dominated_norm R T Y NY hNY mu measure_mu
  (fun t => P (x+h) t-P x t-DP t h) (B (x+h)-B x-DB h) (fun _ => e*NX h) (e*NX h)
  residual (constant _) (local h Uh hd)).
Qed.

End DecayJetIntegralDifferential.
