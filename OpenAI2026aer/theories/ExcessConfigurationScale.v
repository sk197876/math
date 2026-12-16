(** OpenAI (2026), Section 5.4. The mass available for configuration estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP
  CoveringFamilyLaws EuclideanMetricSeparability MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralComparison PartialExtendedOrderLoci
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP SummableRealArithmetic
  StieltjesDistributionFunction RealTotalCharacteristicBounds TopologicalBorel
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureCharacteristicIntegral
  RealMetricBackground MetricProductBackground MetricSubsetBackground
  InnerNormedTopology RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP RealPowerNaturalHausdorff RealPowerExponentOrder RealPowerSuccessor.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian ContactHeatKernel ContactRoom
  ContactBorelSource ContactTransfer ContactMeasure ChargeKernel ChargeRadius
  ChargeTests ChargePeriodic ChargePeriodised ContactWeight ChargeMass FluxWindowMass ExcessRun ExcessScalarUse FluxTiltPrice.

From OpenAI2026aer Require Import FluxPlacement FluxPlacementBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessConfigurationScale.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation U := (@metric_open_ball R X).
Local Notation measure := (set X -> \bar R).
Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation P := (pow (2* pi) (-(m%:R/2))).
Local Notation V := [the metricType R of X].
Local Notation beta := (P* E (-(9/2))).
Local Notation finite := (@aer_contact_finite_measure R V).
Local Notation K := (@aer_contact_gaussian R m).
Local Notation avg l := (@aer_contact_average R m (K l)).


Local Notation line := (real_line_metric R).
Local Notation period := (16*1:R).
Local Notation mid := (@aer_contact_midpoint R m period).
Variables (nu : measure) (y x : X) (l : R).
Local Notation back := (@aer_flux_return R m y l).
Local Notation mu := (@aer_flux_placed R m y l nu).
Local Notation G := (fun s => avg period mu (x,s)).
Local Notation W := (fun t => E t^+2* G (E t)).
Variables (v b T a0 F L0 e : R) (A I : line -> line).
Hypothesis run : @aer_excess_run R v b T a0 10 F L0 A W e I.
Local Notation level := (fun t => 2*t-Lg (I t)).
Local Notation D := (L0*32^+8/beta*64^+m).

(** Source for [aer_excess_configuration_cost]: blueprint eq:ex:dilations.
    The factor does not depend on the level. *)
Definition aer_excess_configuration_cost := D.

(** Source for [aer_excess_configuration_scale]: blueprint eq:ex:dilations
    and eq:ex:rough-height. The required cost grows as the
    eighth power of the ratio of the radii. *)
Theorem aer_excess_configuration_scale (t a u d : R) :
    0 < l -> mdist mid x <= 1 -> finite mu -> 0 < L0 -> E b <= 1 ->
    v <= t <= e -> a <= level t -> 1 <= u -> 32*u <= E F ->
    D*u^+8*E (-a) <= d ->
    let r := l*(u*E t) in
    32*u*E t <= 1 /\
    (nu (B (back x) (32*r)) <= (d*(r/2)^+m)%:E)%E.
Proof.
move=> lp close fm cp high it at0 one room price r.
have sp := real_exponential_positive laws t.
have top : 32*u*E t <= E b.
  apply: (le_trans (ler_wpM2r (ltW sp) room)).
  by rewrite -(real_exponential_add laws) addrC real_exponential_order;
    exact (ltW (aer_excess_run_room run it)).
have cap := le_trans top high.
have up : 1 <= 32*u := le_trans one
  (ler_peMl (le_trans ler01 one) (ler1n R 32)).
have un := lt_le_trans ltr01 up.
have cp0 := mulr_gt0 un sp.
have pp : 0 < period by rewrite mulr1 ltr0n.
have cost := @aer_excess_dilation R T G v b 10 F L0 a0 e A I run t (32*u) it up top.
have h8 : (10:R)-2 = 8 by ring.
rewrite h8 (@real_power_natural_exponent R _ 8 (ltW un)) in cost.
have bound := le_trans cost (ler_wpM2l
  (ltW (mulr_gt0 cp (exprn_gt0 8 un)))
  (ltac:(by rewrite real_exponential_order lerN2) : E (-level t) <= E (-a))).
have trip := @aer_flux_periodic_mass R m mu x period _ _ fm pp cp0 bound.
have inc : B x (32*u*E t) `<=` B x (3*(32*u*E t)).
  by move=> z hz; exact (le_trans hz (ler_peMl (ltW cp0) (ler1n R 3))).
have mass := le_trans (measure_mono (aer_contact_is_measure fm) inc) trip.
have cap3 : 32*u*E t <= 3 by lra.
have paid := @aer_flux_placed_mass R m y l lp nu x (32*u*E t) _ close cap3 mass.
have eqn : l*(32*u*E t) = 32*r by rewrite /r; ring.
rewrite eqn in paid.
split=> //; apply: (le_trans paid).
rewrite lee_fin -mulrA -exprMn [(_*E t)* l]mulrC eqn.
have id : 32*r = 64*(r/2) by field.
rewrite id [(64*(r/2))^+m]exprMn mulrA.
apply: (ler_wpM2r (ltW (exprn_gt0 m
  (divr_gt0 (mulr_gt0 lp (mulr_gt0 (lt_le_trans ltr01 one) sp)) (ltr0n R 2))))).
by apply: (le_trans _ price); rewrite exprMn le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End ExcessConfigurationScale.
