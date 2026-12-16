(** OpenAI (2026), Lemma 6.2. Pay for the tilt and its tail at twice the scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP
  RealMetricBackground InnerMetric InnerNorm GrassmannAbbreviations EuclideanInnerProduct Hom
  MetricClosedBalls CoveringFamilyUP CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow GaussianKernel GaussianTail ExcessTailWeight ChargeKernel FluxWindowGaussian FluxWindowPeak FluxWindowTest FluxTiltPrice.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxWindowPayment.
Variable R : realType.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Variable m : nat.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation P := (pow (2* pi) (-(m%:R/2))).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Variables (x : X) (s L a : R).
Local Notation V := [the metricType R of X].
Local Notation G t := (@aer_gaussian R V x t m).
Local Notation M := (@aer_flux_window R L).
Local Notation C := ((5:R)*2^+m).
Local Notation cb := (@metric_closed_ball R V).
Variable Z : choiceType.
Variables (y : Z -> X) (f e : Z -> R).
Local Notation r z := (mdist x (y z) / s).
Local Notation g t z := (a*(f z* G t (y z))).
Local Notation tilt z := (g s z*(1+(r z)^+2)* e z).
Local Notation tail z := (C/L^+10*(g (2* s) z* e z)).
Hypotheses (sp : 0 < s) (ap : 0 < a) (cf : forall z, 0 <= f z <= 1)
  (en : forall z, 0 <= e z).
Variables (sigma : set Z -> \bar R).
Hypothesis mm : is_measure sigma.
Local Notation int h v := (is_measure_integral sigma (real_total_integrand h) v%:E).

(** Source for [aer_flux_weighted_tilt]: blueprint
    eq:pk:flux-upper and eq:pk:flux-lower. The integral at
    scale 2s controls both the whole weighted tilt and
    its tail beyond the ball of radius Ms. *)
Theorem aer_flux_weighted_tilt (v w h L0 K : R) :
    1 <= L -> C*(L0* pow 2 (K-2)) <= L ->
    w <= L0* pow 2 (K-2)* E (-h) ->
    int (fun z => tilt z) v -> int (fun z => g (2* s) z* e z) w ->
    v <= L* E (-h) /\
    exists t, t <= E (-h)/L^+8 /\ int (fun z => tail z) t.
Proof.
move=> l1 price cost iv iw.
have cn := mulr_ge0 (ler0n R 5) (exprn_ge0 m (ler0n R 2)).
have [pay low] := @aer_flux_tilt_price R w h C L L0 K l1 cn price cost.
split.
- apply: le_trans _ pay.
  apply: (@real_total_integral_le R Z sigma mm _ _ _ _ iv (real_total_integral_scale mm C iw)).
  by move=> z; exact (@aer_flux_tilt_dilation R m x (y z) s a (f z) (e z)
    sp ap (cf z) (en z)).
exists (C/L^+10* w); split=> //.
exact (real_total_integral_scale mm _ iw).
Qed.
End FluxWindowPayment.
