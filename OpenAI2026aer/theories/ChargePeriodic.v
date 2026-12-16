(** OpenAI (2026), Lemma 6.4. The estimate before the removal of the periods. *)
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
  ContactGaussianComparison ChargeKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChargePeriodic.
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
Variable l : R.
Local Notation K := (@aer_contact_gaussian R m l).
Local Notation cube := (@aer_contact_cube R m l).
Local Notation room := (@aer_contact_room R m l).
Hypothesis lp : 0 < l.

(** Source for [aer_charge_periodic_compare]: blueprint
    eq:pk:cc:compare and eq:ct:bad-tail. On the fundamental
    cube use scale twice s in the second term. Only the
    central translate can lie in the open threshold ball. *)
Lemma aer_charge_periodic_compare (x : X) (s J : R) y :
    0 < s -> 0 < J -> room x (J* s) -> cube y ->
    K (x-y,s) <= P/s^+m* chi (U x (J* s)) y + err J 2* K (x-y,2* s).
Proof.
move=> sp jp space cy.
have nn : 0 <= P/s^+m* chi (U x (J* s)) y.
  apply: mulr_ge0; first exact (ltW (divr_gt0 (@aer_charge_normalisation R m)
    (exprn_gt0 m sp))).
  case: (pselect (U x (J* s) y))=> inside.
  - by rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) inside).
  by rewrite (characteristic_off_set (@CharacteristicFunction.laws R X _) inside).
apply: (@aer_contact_kernel_far R m l lp _ _ J _ sp (ltW jp) nn)=> z close.
have eqn : z = 0.
  apply: contrapT=> neq; have nz : z != 0 by apply/eqP.
  by have := @aer_contact_other_images R m l lp x _ y z space cy nz; rewrite leNgt close.
rewrite eqn aer_contact_lattice_zero addr0 aer_contact_difference_distance in close.
rewrite eqn aer_contact_lattice_zero addr0.
have inside : U x (J* s) y := close.
rewrite (characteristic_on_set (@CharacteristicFunction.laws R X _) inside) mulr1.
by split=> //; exact (@aer_charge_peak R m 0 s (x-y) sp).
Qed.

(** Source for [aer_charge_periodic_near]: blueprint
    eq:pk:cc:lower. For the other measure keep the central
    translate alone. *)
Lemma aer_charge_periodic_near (x : X) s y :
    0 < s -> B x (3* s) y -> beta/s^+m <= K (x-y,s).
Proof.
move=> sp inside.
have low := @aer_charge_near R m x s y sp inside.
rewrite aer_charge_central in low.
exact (le_trans low (@aer_contact_kernel_lower R m l lp _ _ sp)).
Qed.
End ChargePeriodic.
