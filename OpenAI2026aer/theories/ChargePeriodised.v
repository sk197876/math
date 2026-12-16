(** OpenAI (2026), Lemma 6.4. The estimate on the fundamental cube. *)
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
  CircularTrigonometrySealed RealTrigonometryUP.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian ContactHeatKernel ContactRoom
  ContactBorelSource ContactTransfer ContactMeasure ChargeKernel ChargeRadius
  ChargeTests ChargePeriodic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChargePeriodised.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation U := (@metric_open_ball R X).
Local Notation measure := (set X -> \bar R).
Local Notation V := [the metricType R of X].
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation P := (@real_power R (2* pi) (-(m%:R/2))).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation G := (fun x s => @aer_gaussian R V x s m).
Local Notation beta := (P* exp0 (-(9/2))).
Local Notation err J b := (exp0 (-(J^+2/4))* b^+m).
Variables (h nu : measure) (Z E : set X) (s u : X -> R).
Variables (kappa theta eta L : R).
Local Notation lambda := (2:R).
Local Notation J := (@aer_charge_radius R m lambda kappa).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation target := ((2* exp0 (9/2)*(4* J)^+m/theta* eta)%:E * nu E)%E.
Variable l : R.
Local Notation K := (@aer_contact_gaussian R m l).
Local Notation cube := (@aer_contact_cube R m l).
Local Notation room := (@aer_contact_room R m l).
Local Notation F := (@aer_contact_average R m K).
Local Notation finite := (@aer_contact_finite_measure R V).

(** Source for [aer_charge_periodised]: blueprint
    pk:contact-charge and pk:completion. Use the doubled
    scale for the upper estimate on nu. For the lower
    estimate exclude noncentral translates by the
    distance from the boundary of the fundamental cube. *)
Theorem aer_charge_periodised :
    (0 < m)%N -> 0 < l -> finite h -> finite nu -> nu (~` cube) = 0%E ->
    0 < kappa -> 0 < theta -> 0 <= eta ->
    (forall x, Z x -> 0 < u x <= s x /\ s x <= L) ->
    (forall x, Z x -> U x (J* s x) `<=` E) ->
    (forall x, Z x -> room x (J* s x)) ->
    (forall x, Z x -> [ /\ theta <= F nu (x,s x), F nu (x,2* s x) <= kappa* theta &
      F h (x,u x) <= eta ]) ->
    (h Z <= target)%E.
Proof.
move=> mp lp fh fn null kp tp en times inside space averages.
have bp := ltr0n R 2.
have big := (@aer_charge_radius_bound R m lambda kappa bp kp).1.
have jp := lt_le_trans (ltr0n R 2) big.
apply: (@aer_charge_tests R m h nu Z cube E s u lambda kappa theta eta L
  mp (aer_contact_is_measure fh) (aer_contact_is_measure fn) null bp kp tp en times inside).
- move=> x _; apply: (@aer_contact_borel_sets R V _ fn).
  apply: open_borel_set; exact: metric_open_ball_open.
- move=> x _; apply: (@aer_contact_borel_sets R V _ fh).
  apply: closed_borel_set; exact: metric_closed_ball_closed.
- move=> x zx.
  have [high cap _] := @averages x zx.
  have /andP[up us] := (@times x zx).1.
  have sp := lt_le_trans up us.
  have dp := mulr_gt0 bp sp.
  exists (fun y => K (x-y,s x)),(fun y => K (x-y,2* s x)),
    (F nu (x,s x)),(F nu (x,2* s x)); split=> //.
  + exact (@aer_contact_gaussian_integral R m l lp nu x (s x) fn sp).
  + exact (@aer_contact_gaussian_integral R m l lp nu x _ fn dp).
  by move=> y; exact (@aer_charge_periodic_compare R m l lp x (s x) J y
    sp jp (@space x zx)).
move=> x zx.
have [_ _ cap] := @averages x zx.
have up := (andP (@times x zx).1).1.
exists (fun y => K (x-y,u x)),(F h (x,u x)); split=> //.
- exact (@aer_contact_gaussian_integral R m l lp h x _ fh up).
- by move=> y; exact (ltW (@aer_contact_gaussian_positive R m l (x-y) _ lp up)).
by move=> y; exact (@aer_charge_periodic_near R m l lp x (u x) y up).
Qed.
End ChargePeriodised.
