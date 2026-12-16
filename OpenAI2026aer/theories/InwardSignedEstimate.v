(** OpenAI (2026), Theorem 3.1. The signed estimate in physical units. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls MeasureUP MeasureIntegralUP SummableRealFunctionUP
  RealExponentialUP RealExponentialSealed.
From OpenAI2026aer Require Import SignedExcessRates MassExcess ChartPullback InwardSignedWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardSignedEstimate.
Variables (R : realType) (m n : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation E := (@RealExponential.exponential R).
Local Notation rate := (@aer_signed_rate R).
Variables (S : set X) (nu H D Lambda : set X -> \bar R) (rho : set Y -> \bar R)
  (phi : X -> Y) (psi : Y -> X) (K : set Y) (Q : nat).
Local Notation back := (aer_chart_lift phi psi K).
Local Notation mass := (aer_mass_excess S nu H (Q%:R:R)).
Local Notation action := (aer_corrected_excess S nu H (Q%:R:R) D).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variables (varkappa kappa C t0 : R) (z : Y) (l gamma : R).
Local Notation cell := (metric_closed_ball z (4* l)).
Local Notation patch := (psi @` cell).
Local Notation tau := ((rho cell + (D patch + Lambda patch))%E).


(** Source for [aer_inward_signed_estimate]: blueprint sx:signed,
    eq:sx:signed:ball to eq:sx:signed:conclusion. The measure rho is
    the variation in coordinates, whereas D and Lambda are measures
    on the ambient space. The hypotheses on the chart and on
    these measures enter the proof of this estimate. *)
Definition aer_inward_signed_estimate :=
  0 < l -> cell `<=` K ->
  forall t : R, t0 <= t ->
    (tau <= (E (-t)* l^+m)%:E)%E ->
    (varkappa = 0 \/ gamma <= E (-(kappa*t))) ->
    forall (w : Y -> R) (a b : R),
      aer_inward_signed_weight z l w ->
      action (back w) a -> int Lambda (back w) b ->
      a-C*b <= E (-rate Q t)*E (-t)* l^+m.

(** Source for [aer_inward_signed_physical]: blueprint eq:in:bulksigned.
    Unfold the corrected excess on one ball, keeping the factor
    of two in front of the signed mass. *)
Lemma aer_inward_signed_physical t w a b c :
  aer_inward_signed_estimate ->
  0 < l -> cell `<=` K -> t0 <= t ->
  (tau <= (E (-t)* l^+m)%:E)%E -> gamma <= E (-(kappa*t)) ->
  aer_inward_signed_weight z l w ->
  mass (back w) a -> int D (back w) b -> int Lambda (back w) c ->
  2*a <= b+C*c+E (-rate Q t)*E (-t)* l^+m.
Proof.
move=> signed lp room low small physical weight ia ib ic.
have test : action (back w) (2*a-b) by exists a,b.
have := signed lp room t low small (or_intror physical) w _ _ weight test ic.
lra.
Qed.
End InwardSignedEstimate.
