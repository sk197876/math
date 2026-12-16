(** OpenAI (2026), Lemma 6.2. The mass of the enlarged ball. *)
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
  ChargeTests ChargePeriodic ChargePeriodised ContactWeight ChargeMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxWindowMass.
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

(** Source for [aer_flux_periodic_mass]: blueprint
    eq:pk:cube-range. Apply the lower estimate on the
    tripled ball at the enlarged scale. *)
Theorem aer_flux_periodic_mass (nu : measure) (x : X) (l u a : R) :
    finite nu -> 0 < l -> 0 < u -> avg l nu (x,u) <= a ->
    (nu (B x (3* u)) <= (a/beta* u^+m)%:E)%E.
Proof.
move=> fn lp up cap.
have bp := mulr_gt0 (@aer_charge_normalisation R m)
  (real_exponential_positive laws (-(9/2))).
apply: (@aer_charge_upper R m nu x (aer_contact_is_measure fn) u beta a _
  (fun y => K l (x-y,u)) up bp cap).
- apply: (@aer_contact_borel_sets R V _ fn).
  by apply: closed_borel_set; exact: metric_closed_ball_closed.
- exact (@aer_contact_gaussian_integral R m l lp nu x u fn up).
- by move=> y; exact (ltW (@aer_contact_gaussian_positive R m l (x-y) u lp up)).
by move=> y; exact (@aer_charge_periodic_near R m l lp x u y up).
Qed.

(** Source for [aer_flux_window_mass]: blueprint
    eq:pk:moment-dilation. The polynomial loss from the
    dilation can be absorbed in one power of L. The bound
    is in units of the original ball. *)
Theorem aer_flux_window_mass (nu : measure) (x : X)
    (l s u L0 a L K0 : R) (n : nat) :
    finite nu -> 0 < l -> 0 < s -> 1 <= u -> 0 < L0 ->
    K0-2+m%:R <= n%:R -> L0/beta* u^+n <= L ->
    avg l nu (x,u* s) <= L0* pow u (K0-2)* E (-a) ->
    (nu (B x (3*(u* s))) <= (L* E (-a)* s^+m)%:E)%E.
Proof.
move=> fn lp sp one l0 size price bound.
have up := lt_le_trans ltr01 one.
have bp := mulr_gt0 (@aer_charge_normalisation R m)
  (real_exponential_positive laws (-(9/2))).
apply: le_trans (aer_flux_periodic_mass fn lp (mulr_gt0 up sp) bound) _.
rewrite lee_fin [(u* s)^+m]exprMn mulrA.
apply: (ler_wpM2r (ltW (exprn_gt0 m sp))).
have cost : pow u (K0-2)* u^+m <= u^+n.
  rewrite -(@real_power_natural_exponent R u m (ltW up))
    -(@real_power_natural_exponent R u n (ltW up))
    -real_power_add_exponents_positive //.
  exact (real_power_exponent_order_above_one one size).
have cmp := le_trans (ler_wpM2l (ltW (divr_gt0 l0 bp)) cost) price.
apply: le_trans _ (ler_wpM2r (ltW (real_exponential_positive laws (-a))) cmp).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End FluxWindowMass.
