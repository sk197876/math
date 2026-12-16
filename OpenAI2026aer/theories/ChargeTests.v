(** OpenAI (2026), Lemma 6.4. The two tests of the charge and the test of the projection. *)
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
From OpenAI2026aer Require Import GaussianKernel ChargeBalls ChargeMass ChargeKernel ChargeRadius.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChargeTests.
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
Variables (h nu : measure) (Z D E : set X) (s u : X -> R).
Variables (lambda kappa theta eta L : R).
Local Notation J := (@aer_charge_radius R m lambda kappa).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation target := ((2* exp0 (9/2)*(4* J)^+m/theta* eta)%:E * nu E)%E.

(** Source for [aer_charge_tests]: blueprint pk:contact-charge,
    eq:pk:cc:nu to eq:pk:cc:conclusion. The two estimates
    on nu need only hold on the same set of full measure.
    The kernel used for h may have the smaller scale u. *)
Theorem aer_charge_tests :
    (0 < m)%N -> is_measure h -> is_measure nu -> nu (~` D) = 0%E ->
    0 < lambda -> 0 < kappa -> 0 < theta -> 0 <= eta ->
    (forall x, Z x -> 0 < u x <= s x /\ s x <= L) ->
    (forall x, Z x -> U x (J* s x) `<=` E) ->
    (forall x, Z x -> measure_measurable nu (U x (J* s x))) ->
    (forall x, Z x -> measure_measurable h (B x (3* u x))) ->
    (forall x, Z x -> exists (f g : X -> R) a b,
      [ /\ int nu f a, int nu g b, theta <= a, b <= kappa* theta &
        forall y, D y ->
          f y <= P/(s x)^+m* chi (U x (J* s x)) y + err J lambda* g y ]) ->
    (forall x, Z x -> exists (f : X -> R) w, [ /\ int h f w, w <= eta,
      forall y, 0 <= f y & forall y, B x (3* u x) y -> beta/(u x)^+m <= f y ]) ->
    (h Z <= target)%E.
Proof.
move=> mp mh mn null lp kp tp en times inside meas mb first second.
have [big tail] := @aer_charge_radius_bound R m lambda kappa lp kp.
have jp := lt_le_trans (ltr0n R 2) big.
have pp := @aer_charge_normalisation R m.
have bp := mulr_gt0 pp (real_exponential_positive laws (-(9/2))).
have ap := divr_gt0 tp (mulr_gt0 (mulr_gt0 (ltr0n R 2) pp) (exprn_gt0 m jp)).
have bn := divr_ge0 en (ltW bp).
have up x (zx : Z x) := (andP (@times x zx).1).1.
have sp x (zx : Z x) := lt_le_trans (@up x zx) (andP (@times x zx).1).2.
have bound x (zx : Z x) := ler_wpM2l (ltW jp) (@times x zx).2.
have small x (zx : Z x) : 2* u x <= J* s x.
  exact (le_trans (ler_wpM2l (ler0n R 2) (andP (@times x zx).1).2)
    (ler_wpM2r (ltW (@sp x zx)) big)).
rewrite -(@aer_charge_coefficient R m theta eta J tp jp).
apply: (@aer_charge_balls R m Z (fun x => J* s x) u mp up small
  h nu E (J* L) _ _ mh mn ap bn bound inside meas).
- move=> x zx.
  have [f [g [a [b [ia ib lower upper cmp]]]]] := @first x zx.
  have ep := mulr_gt0 (real_exponential_positive laws (-(J^+2/4))) (exprn_gt0 m lp).
  have cost : err J lambda* b <= theta/2.
    apply: le_trans (ler_wpM2l (ltW ep) upper) _.
    rewrite mulrA (_ : theta/2 = 1/2* theta); last by field.
    exact (ler_wpM2r (ltW tp) tail).
  exact (@aer_charge_lower R m nu x mn (s x) J P theta (err J lambda) a b f g D
    (@sp x zx) jp pp lower cost null (@meas x zx) ia ib cmp).
move=> x zx.
have [f [w [iw cap pos test]]] := @second x zx.
exact (@aer_charge_upper R m h x mh (u x) beta eta w f
  (@up x zx) bp cap (@mb x zx) iw pos test).
Qed.
End ChargeTests.
