(** OpenAI (2026), Section 5.4. The balls for the two configuration estimates. *)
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

From OpenAI2026aer Require Import FluxPlacement FluxPlacementBalls
  ExcessConfigurationScale ExcessAdjusted.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessConfigurationBudget.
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
Local Notation D := (@aer_excess_configuration_cost R m L0).


Variables (Q : set X) (t a M : R).
Local Notation adj := (@aer_excess_adjusted R).
Local Notation d := (E (-adj a)).
Local Notation r := (fun u => l*(u*E t)).
Hypotheses (lp : 0 < l) (room : B y (4* l) `<=` Q) (close : mdist mid x <= 1)
  (fm : finite mu) (cp : 0 < L0) (high : E b <= 1)
  (it : v <= t <= e) (at0 : a <= level t)
  (one : 1 <= a) (wide : 32*(4*a) <= E F).
Local Notation budget := (fun u c : R =>
  ([ /\ 32*(u)*E t <= 1, 32*r u <= l, B (back x) (32*r u) `<=` Q &
    (nu (B (back x) (32*r u)) <= (c*(r u/2)^+m)%:E)%E ])).

(** Source for [aer_excess_configuration_budget]: blueprint
    eq:ex:dilations. The same compact chart contains all
    the enlarged closed balls. *)
Theorem aer_excess_configuration_budget u c :
    1 <= u <= 4*a -> D*u^+8*E (-a) <= c -> budget u c.
Proof.
move=> /andP[up cap] price.
have scale := le_trans (ler_wpM2l (ler0n R 32) cap) wide.
have [first mass] := @aer_excess_configuration_scale R m nu y x l v b T a0 F L0 e
  A I run t a u c lp close fm cp high it at0 up scale price.
have small : 32*r u <= l.
  by rewrite mulrCA [32*(_*_)]mulrA;
    exact (ler_piMr (ltW lp) first).
split=> // z hz; apply: room.
have cen : mdist y (back x) <= l.
  by rewrite -{1}(@aer_flux_centre R m y l) (@aer_flux_return_distance R m y l lp);
    exact (ler_piMr (ltW lp) close).
have outer := le_trans hz small.
change (is_true (mdist y z <= 4* l)).
by have := metric_triangle y (back x) z; move: lp; lra.
Qed.

Hypotheses (mn : 0 <= M) (price : D <= M) (enough : M*4^+8 <= a^+8).

(** Source for [aer_excess_configuration_inner]: blueprint ex:barrier.
    The inner ball keeps the cost of the original level. *)
Lemma aer_excess_configuration_inner : budget 1 (M*E (-a)).
Proof.
apply: aer_excess_configuration_budget.
- by apply/andP; split=> //; move: one; lra.
by rewrite expr1n mulr1; exact (ler_wpM2r (ltW (real_exponential_positive laws _)) price).
Qed.

(** Source for [aer_excess_configuration_outer]: blueprint
    eq:ex:rough-height and eq:ex:transition. *)
Lemma aer_excess_configuration_outer u : 1 <= u <= 4*a -> budget u d.
Proof.
move=> ui; apply: (aer_excess_configuration_budget ui).
have ap := lt_le_trans ltr01 one.
rewrite (aer_excess_adjusted_cost ap) (ler_pM2r (real_exponential_positive laws _)).
have un := le_trans ler01 (andP ui).1.
apply: (le_trans (ler_wpM2r (exprn_ge0 _ un) price)).
apply: (le_trans (ler_wpM2l mn (lerXn2r 8 un (le_trans un (andP ui).2) (andP ui).2))).
rewrite exprMn mulrA.
by apply: (le_trans (ler_wpM2r (exprn_ge0 8 (ltW ap)) enough)); rewrite -exprD.
Qed.

(** Source for [aer_excess_separated_budget]: blueprint
    eq:ex:threshold-cells and eq:ct:separated-estimate.
    The majority ball has one sixteenth of this radius. *)
Theorem aer_excess_separated_budget :
    let b0 := 32*a*E t in
    [ /\ 2*b0 <= 1, 0 < l*b0 <= l, B (back x) (4*(l*b0)) `<=` Q &
      (nu (B (back x) (4*(l*b0))) <= (d*(l*b0)^+m)%:E)%E ].
Proof.
move=> b0.
have ap := lt_le_trans ltr01 one.
have eqn : 32*r (4*a) = 4*(l*b0) by rewrite /b0; ring.
have cap : 1 <= 4*a <= 4*a by rewrite lexx; move: one; lra.
have [width short inside mass] := aer_excess_configuration_outer cap.
rewrite eqn in short inside mass.
have sp := real_exponential_positive laws t.
have bp := mulr_gt0 (mulr_gt0 (ltr0n R 32) ap) sp.
have vp := mulr_gt0 lp bp.
split=> //.
- have eqn0 : 32*(4*a)*E t = 4*b0 by rewrite /b0; ring.
  by rewrite eqn0 in width; lra.
- by rewrite vp; lra.
apply: (le_trans mass); rewrite lee_fin.
apply: (ler_wpM2l (ltW (real_exponential_positive laws _))).
have nn := ltW (divr_gt0 (mulr_gt0 lp (mulr_gt0 (mulr_gt0 (ltr0n R 4) ap) sp))
  (ltr0n R 2)).
by apply: (lerXn2r m nn (ltW vp)); lra.
Qed.
End ExcessConfigurationBudget.
