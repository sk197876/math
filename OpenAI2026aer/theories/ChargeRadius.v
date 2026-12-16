(** OpenAI (2026), Lemma 6.4. Choice of the threshold radius. *)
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
From OpenAI2026aer Require Import GaussianKernel ChargeKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChargeRadius.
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

(** Source for [aer_charge_radius]: blueprint eq:pk:cc:constants.
    The ratio of scales is b. The maximum also permits
    positive values of kappa below one. *)
Definition aer_charge_radius (b kappa : R) :=
  2* Num.sqrt (Num.max 1 (log0 (2* b^+m* kappa))).

(** Source for [aer_charge_radius_bound]: blueprint eq:pk:cc:L.
    The contribution of the tail is at most half the
    lower bound for the average at the first scale. *)
Theorem aer_charge_radius_bound (b kappa : R) :
    0 < b -> 0 < kappa ->
    let J := aer_charge_radius b kappa in
    2 <= J /\ err J b * kappa <= 1/2.
Proof.
move=> bp kp J.
pose a := Num.max 1 (log0 (2* b^+m* kappa)).
have lp := mulr_gt0 (mulr_gt0 (ltr0n R 2) (exprn_gt0 m bp)) kp.
have big : 1 <= a by rewrite /a le_max lexx.
have ln : log0 (2* b^+m* kappa) <= a by rewrite /a le_max lexx orbT.
have an := le_trans ler01 big.
have sq : J^+2/4 = a.
  rewrite /J /aer_charge_radius exprMn (sqr_sqrtr an); by rewrite /a; field.
split.
- have pre := ler_wsqrtr big; rewrite sqrtr1 in pre.
  by apply: ler_peMr; first exact (ler0n R 2).
have bound : 2* b^+m* kappa <= exp0 a.
  by rewrite -[leLHS](real_exponential_logarithm laws lp) real_exponential_order.
rewrite sq real_exponential_negative_inverse -mulrA mulrC ler_pdivrMr
  ?(real_exponential_positive laws) //.
rewrite (_ : (1:R)/2* exp0 a = exp0 a/2); last by field.
by rewrite ler_pdivlMr ?ltr0n // mulrC mulrA.
Qed.

(** Source for [aer_charge_coefficient]: blueprint
    eq:pk:cc:conclusion. The normalising factor cancels. *)
Lemma aer_charge_coefficient (theta eta J : R) :
    0 < theta -> 0 < J ->
    4^+m/(theta/(2* P* J^+m))*(eta/beta) =
      2* exp0 (9/2)*(4* J)^+m/theta* eta.
Proof.
move=> tp jp.
have pp := @aer_charge_normalisation R m.
have ep := real_exponential_positive laws (9/2).
have fp := exprn_gt0 m jp.
rewrite real_exponential_negative_inverse exprMn.
by field; rewrite ?(gt_eqF tp) ?(gt_eqF pp) ?(gt_eqF ep) ?(gt_eqF fp).
Qed.
End ChargeRadius.
