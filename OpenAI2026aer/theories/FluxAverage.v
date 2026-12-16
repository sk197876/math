(** OpenAI (2026), Lemma 6.2. A point with bounded weighted square. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  RealTotalCharacteristicBounds CardinalProductCounterexample.
From OpenAI2026aer Require Import IntegralCauchy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxAverage.
Variable R : realType.

Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation ae := (measure_almost_everywhere mu).


(** Source for [aer_flux_average]: blueprint eq:pk:moment-dilation.
    A subset of prescribed outer measure contains a point
    at which the weighted square of the multiplier is small. *)
Lemma aer_flux_average (A : set X) (F : X -> R) (u c v : R) :
    0 < c -> (v%:E <= mu A)%E -> int F u -> (forall x, 0 <= F x) ->
    u < c* v -> exists x, A x /\ F x <= c.
Proof.
move=> cp mass iu fn small; apply: contrapT=> bad.
pose D := [set x | c < F x].
have md : measure_measurable mu D :=
  @real_total_positive_level_measurable R X mu mm _ c iu.1.
have sub : A `<=` D.
  move=> x ax; rewrite /D /= ltNge; apply/negP=> h; apply: bad; by exists x.
have lower := @real_total_integral_level_lower_bound R X mu mm D _ _ c md cp iu
  fn (fun x dx => ltW dx).
have cn : (0 <= c%:E)%E by rewrite lee_fin; exact (ltW cp).
have le := le_trans (lee_wpmul2l cn (le_trans mass (measure_mono mm sub))) lower.
by move: le; rewrite -EFinM lee_fin leNgt small.
Qed.
End FluxAverage.
