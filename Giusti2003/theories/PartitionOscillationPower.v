(** Giusti (2003), Theorem 2.14, p. 67.
    On a partition cell, the pth power of the mean oscillation multiplied
    by its mass is bounded by the pth moment of the field times 2^p. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureLpNorm
  MeasureVectorIntegralUP PartialFunctionBasic PartialNormPower PartialNormProduct
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness
  MeasureHolderNormProduct MeasureIntegralComparison MeasurableFunctionUP MeasurableTotalBasic
  MeasureVectorIntegralBound TotalNonnegativeProductIntegral
  SummableRealFunctionUP FiniteMeasureBoundedNorm
  RealTotalCharacteristicBounds LatticeL1ApproximationLaws
  RealPower RealPowerContinuity RealPowerDivision RealPowerSuccessor HomogeneousAnnulusPolarIntegrable
  ExtendedPositivePower.
From Giusti2003 Require Import CampanatoLoneOscillation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PartitionOscillationPower.
Variables (R : realType) (X : choiceType) (V : lmodType R).
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation T := (real_norm_metric_space hN).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation S := (real_norm_metric_space GS).
Local Notation NS := (fun z : R^o => (`|z|)%R).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_2_14_cell_lone_holder (u : X -> V) (m p q l : R) :
  mu setT = m%:E -> 1 < p -> 1 < q -> p^-1+q^-1 = 1 ->
  is_measure_measurable_function mu (partial_function_total (u : X -> T)) ->
  Int (fun x => real_power (N (u x)) p) l ->
  exists b : R, 0 <= b /\ Int (fun x => N (u x)) b /\
    b <= real_power l p^-1 * real_power m q^-1.
Proof.
move=> hMass hp hq hpq hu hL.
pose one := partial_function_total (fun _ : X => (1 : S)).
have hOne := @measurable_total_constant R X S mu hm 1.
have huP : is_measure_integral mu (partial_norm_power N p (partial_function_total (u : X -> T))) l%:E.
  apply: (measure_integral_graph_equivalent _ hL)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=; split.
  - by move=> hz; exists (u x : T).
  - move=> [w [hw hz]]; change (u x=w) in hw; by rewrite hw.
have hUn := @measure_lp_norm_of_integral R X V N hN mu p
  (partial_function_total (u : X -> T)) _ hm (ltW hp) hu huP.
rewrite /extended_positive_power /= in hUn.
have hOneI := @finite_measure_constant_integral R X mu hm m 1 hMass.
rewrite mul1r in hOneI.
have hOneP : is_measure_integral mu (partial_norm_power NS q one) m%:E.
  apply: (measure_integral_graph_equivalent _ hOneI)=> x z.
  change ((1:R)%:E = z <-> exists w : S, (1:S)=w /\ (real_power `|w| q)%:E=z).
  split.
  - by move=> <-; exists (1:S); rewrite normr1 real_power_one_base.
  - by move=> [w [<- hw]]; rewrite normr1 real_power_one_base in hw.
have hOneN := @measure_lp_norm_of_integral R X R^o NS GS mu q one _
  hm (ltW hq) hOne hOneP.
rewrite /extended_positive_power /= in hOneN.
have [e [he0 [he hB]]] := @measure_holder_finite_norms R X V R^o N NS hN GS
  mu hm p q _ _ (partial_function_total (u : X -> T)) one
  (ltW hp) (ltW hq) hpq hu hOne hUn hOneN.
have hBactual : Int (fun x => N (u x)) e.
  apply: (measure_integral_graph_equivalent _ he)=> x z.
  rewrite (@partial_norm_product_graph R X V R^o N NS hN GS
    (partial_function_total (u : X -> T)) one x z) real_total_integrand_graph; split.
  - move=> [v [w [hv [hw hz]]]].
    change (u x=v) in hv; change ((1:S)=w) in hw.
    by rewrite -hv -hw normr1 mulr1 in hz.
  - move=> hz; exists (u x : T),(1:S); by rewrite normr1 mulr1.
by exists e; split=> //; split.
Qed.

Theorem giusti_2_14_cell_oscillation_power (u : X -> V)
    (m p q b l : R) (y : V) :
  0 < m -> mu setT = m%:E ->
  1 < p -> 1 < q -> p^-1+q^-1 = 1 ->
  0 <= l ->
  is_measure_vector_integral mu (partial_function_total (u : X -> T)) y ->
  Int (fun x => N (u x)) b -> Int (fun x => real_power (N (u x)) p) l ->
  let avg := m^-1 *: y in
  exists d : R, Int (fun x => N (u x-avg)) d /\
    m * real_power (d/m) p <= real_power 2 p * l.
Proof.
move=> hm0 hMass hp hq hpq hl0 hU hb hL avg.
have [e [_ [hBactual hB]]] := @giusti_2_14_cell_lone_holder u m p q l
  hMass hp hq hpq hU.1.2.1.1 hL.
have eB := EFin_inj (measure_integral_unique hb hBactual).
rewrite -eB in hB.
have [d [hd hD]] := @giusti_2_14_vector_lone_oscillation R X V N hN mu hm u m b y
  hm0 hMass hU hb.
have d0 : 0 <= d.
  have h := @measure_integral_monotone R X mu hm _ _ 0%:E d%:E
    (real_total_zero_integral hm) hd
    (@real_total_pointwise_order_almost R X mu hm _ _
      (fun x => real_seminorm_nonnegative hN.1 (u x-avg))).
  by move: h; rewrite lee_fin.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hmInv : 0 < m^-1 by rewrite invr_gt0.
have hbD : d/m <= (2*real_power l p^-1)*(real_power m q^-1/m).
  have hbD0 : d <= (2*real_power l p^-1)*real_power m q^-1.
    apply: le_trans hD _.
    rewrite -mulrA.
    exact: (@ler_wpM2l R 2 (@ler0n R 2) _ _ hB).
  have h := @ler_wpM2r R m^-1 (ltW hmInv) _ _ hbD0.
  by rewrite mulrA.
have hmP : real_power m q^-1/m = real_power m (-p^-1).
  have eExp : q^-1 + (-1) = -p^-1 by lra.
  have hProd := @real_power_add_exponents_positive R m q^-1 (-1) hm0.
  rewrite eExp in hProd.
  have hNeg : real_power m (-1) = m^-1.
    rewrite (@real_power_inverse_exponent R m (-1) hm0) opprK.
    by rewrite real_power_one_exponent ?ltW.
  by rewrite hProd hNeg.
have hMPow : real_power (real_power m (-p^-1)) p = m^-1.
  have hInvPow : real_power m (-p^-1) = real_power m^-1 p^-1.
    rewrite real_power_inverse_base //.
    by rewrite (@real_power_inverse_exponent R m (-p^-1) hm0) opprK.
  by rewrite hInvPow real_power_inverse_power ?invr_ge0 ?ltW.
have hNonneg : 0 <= d/m by rewrite divr_ge0 // ltW.
have hP := @real_power_monotone R (d/m) _ p hNonneg hbD hp0.
exists d; split=> //.
apply: le_trans (@ler_wpM2l R m (ltW hm0) _ _ hP) _.
rewrite hmP !real_power_product ?real_power_nonnegative ?ler0n //.
rewrite real_power_inverse_power // hMPow.
by rewrite mulrCA mulfV ?mulr1 // lt0r_neq0.
exact: mulr_ge0 (@ler0n R 2) (real_power_nonnegative _ _).
Qed.
End PartitionOscillationPower.
