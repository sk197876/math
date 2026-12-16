(** OpenAI (2026), Lemma 6.4. Estimates of the two ball measures. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP
  CoveringFamilyLaws EuclideanMetricSeparability MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralComparison PartialExtendedOrderLoci
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP SummableRealArithmetic
  StieltjesDistributionFunction RealTotalCharacteristicBounds TopologicalBorel
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureCharacteristicIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChargeMass.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation U := (@metric_open_ball R X).
Local Notation measure := (set X -> \bar R).
Variables (mu : measure) (x : X).
Hypothesis mm : is_measure mu.
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation chi := (@CharacteristicFunction.value R X).

(** Source for [aer_charge_upper]: blueprint eq:pk:cc:derivative.
    Only the pointwise lower bound for the kernel on the
    tripled ball and its nonnegativity elsewhere are used. *)
Lemma aer_charge_upper (u beta eta w : R) (f : X -> R) :
    0 < u -> 0 < beta -> w <= eta ->
    measure_measurable mu (B x (3* u)) -> int f w ->
    (forall y, 0 <= f y) ->
    (forall y, B x (3* u) y -> beta/u^+m <= f y) ->
    (mu (B x (3* u)) <= (eta/beta* u^+m)%:E)%E.
Proof.
move=> up bp cap meas ih fn lower.
have vp := exprn_gt0 m up.
have cp := divr_gt0 bp vp.
have le := @real_total_integral_level_lower_bound R X mu mm _ _ _ _
  meas cp ih fn lower.
have nn : (0 <= ((beta/u^+m)^-1)%:E)%E by rewrite lee_fin invr_ge0 (ltW cp).
have cmp := lee_wpmul2l nn (le_trans le (ltac:(by rewrite lee_fin) : (w%:E <= eta%:E)%E)).
rewrite muleA -EFinM mulVf ?(gt_eqF cp) // mul1e -EFinM in cmp.
rewrite (_ : eta/beta* u^+m = (beta/u^+m)^-1* eta); first exact cmp.
by field; rewrite ?(gt_eqF bp) ?(gt_eqF vp).
Qed.

(** Source for [aer_charge_lower]: blueprint eq:pk:cc:nu
    and eq:pk:cc:compare. Subtract the estimate for the
    second kernel from the integral of the first one.
    There is no finiteness hypothesis on the total mass. *)
Lemma aer_charge_lower (s J P theta e a b : R) (f g : X -> R) (D : set X) :
    0 < s -> 0 < J -> 0 < P -> theta <= a -> e* b <= theta/2 ->
    mu (~` D) = 0%E -> measure_measurable mu (U x (J* s)) ->
    int f a -> int g b ->
    (forall y, D y -> f y <= P/s^+m* chi (U x (J* s)) y+e* g y) ->
    ((theta/(2* P* J^+m)*(J* s)^+m)%:E <= mu (U x (J* s)))%E.
Proof.
move=> sp jp pp lower cost null meas ia ib cmp.
pose A := U x (J* s).
case: (ltP (mu A) (+oo%E : \bar R))=> [fin|inf0]; last exact (le_trans (leey _) inf0).
have fn : mu A \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative mm A)).
have ic : int (chi A) (fine (mu A)).
  rewrite (fineK fn); exact (@measure_characteristic_integral R X mu mm A _
    (@CharacteristicFunction.laws R X A) meas).
have rhs := real_total_integral_add mm (real_total_integral_scale mm (P/s^+m) ic)
  (real_total_integral_scale mm e ib).
have le : a <= P/s^+m* fine (mu A)+e* b.
  rewrite -lee_fin; apply: (@measure_integral_monotone R X _ mm _ _ _ _ ia rhs).
  apply: (@measure_almost_everywhere_mono R X _ mm D _ _ null)=> y dy.
  exists (f y)%:E,(P/s^+m* chi A y+e* g y)%:E; split.
  - by apply/real_total_integrand_graph.
  by split; [apply/real_total_integrand_graph|rewrite lee_fin; exact (@cmp y dy)].
have half : theta/2 <= P/s^+m* fine (mu A) by move: lower cost le; lra.
have vp := exprn_gt0 m sp.
have qp := exprn_gt0 m jp.
rewrite -[mu (U x (J* s))](fineK fn) lee_fin.
rewrite -(ler_pM2l (divr_gt0 pp vp)).
apply: le_trans _ half.
rewrite exprMn.
rewrite (_ : P/s^+m*(theta/(2* P* J^+m)*(J^+m* s^+m)) = theta/2); first exact: lexx.
by field; rewrite ?(gt_eqF pp) ?(gt_eqF vp) ?(gt_eqF qp).
Qed.
End ChargeMass.
