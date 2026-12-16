(** OpenAI (2026), Lemma 6.4. Charging sets of contact centres. *)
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
From OpenAI2026aer Require Import GaussianKernel ChargeKernel ChargeRadius ChargeTests.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChargeEuclidean.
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
Local Notation lambda := (Num.sqrt (2:R)).
Local Notation J := (@aer_charge_radius R m lambda kappa).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation target := ((2* exp0 (9/2)*(4* J)^+m/theta* eta)%:E * nu E)%E.

(** Source for [aer_lemma_6_4]: OpenAI (2026), Lemma 6.4,
    blueprint pk:contact-charge. The measures of sets of
    centres are outer measures. Only the indicated balls
    need be measurable. *)
Theorem aer_lemma_6_4 :
    (0 < m)%N -> is_measure h -> is_measure nu ->
    0 < kappa -> 0 < theta -> 0 <= eta ->
    (forall x, Z x -> 0 < u x <= s x /\ s x <= L) ->
    (forall x, Z x -> U x (J* s x) `<=` E) ->
    (forall x, Z x -> measure_measurable nu (U x (J* s x))) ->
    (forall x, Z x -> measure_measurable h (B x (3* u x))) ->
    (forall x, Z x -> exists a b c, [ /\
      int nu (G x (s x)) a, int nu (G x (lambda* s x)) b,
      int h (G x (u x)) c & [ /\ theta <= a, b <= kappa* theta & c <= eta ] ]) ->
    2 <= J /\ (h Z <= target)%E.
Proof.
move=> mp mh mn kp tp en times inside meas mb averages.
have lp : 0 < lambda by rewrite sqrtr_gt0 ltr0n.
have sq : lambda^+2 = 2 by rewrite sqr_sqrtr ?ler0n.
have big := (@aer_charge_radius_bound R m lambda kappa lp kp).1.
have jp := lt_le_trans (ltr0n R 2) big.
split=> //.
have null : nu (~` setT) = 0%E by rewrite setCT; exact (measure_empty mn).
apply: (@aer_charge_tests R m h nu Z setT E s u lambda kappa theta eta L
  mp mh mn null lp kp tp en times inside meas mb).
- move=> x zx.
  have [a [b [c [ia ib _ [high cap _]]]]] := @averages x zx.
  have /andP[up us] := (@times x zx).1.
  exists (G x (s x)),(G x (lambda* s x)),a,b; split=> // y _.
  exact (@aer_charge_compare R m x (s x) J lambda y (lt_le_trans up us) jp lp sq).
move=> x zx.
have [a [b [c [_ _ ic [_ _ cap]]]]] := @averages x zx.
have up := (andP (@times x zx).1).1.
exists (G x (u x)),c; split=> //.
- by move=> y; exact (ltW (@aer_gaussian_positive R V x _ m up y)).
by move=> y; exact (@aer_charge_near R m x (u x) y up).
Qed.
End ChargeEuclidean.
