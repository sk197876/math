(** Federer (1969), 4.5.15, p. 511. The finite-ball Hölder step
    with p=n has radial exponent n-1 and precisely the
    normalized coefficient gamma printed in the example. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  RealNormUP NormMetric RealMetricBackground EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  EuclideanBallVolume EuclideanClosedBallVolume MetricClosedBalls TopologicalBorel
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral MeasureLpNorm MeasureLpPowerIntegral
  MeasurableFunctionUP MeasureIntegralGraphEquivalence
  MeasurableNormPower PartialFunctionUP PartialNormPower SummableRealFunctionUP TotalScalarLpUP
  RealTotalMeasurabilityProjection TotalScalarMeasurability
  RealPower RealPowerDivision RealPowerNaturalHausdorff RealPowerContinuity RealPowerSuccessor
  MeasureHolderFiniteSet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalBallIntegral.
Variables (R : realType) (j : nat).
Local Notation n := j.+2.
Local Notation p := (n%:R : R).
Local Notation alpha := (euclidean_unit_ball_volume R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation RT := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation mu := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).

(** Source for [subgraph_critical_ball_coefficient]: the displayed
    gamma in the critical example of Federer 4.5.15, p. 511. *)
Definition subgraph_critical_ball_coefficient (I : R) : R :=
  real_power (I/alpha) p^-1.

Local Lemma critical_ball_scaling (I r : R) : 0 <= I -> 0 < r ->
  real_power I p^-1 * real_power (alpha*r^+n) (1-p^-1) =
    subgraph_critical_ball_coefficient I * alpha * r^+j.+1.
Proof.
move=> hI hr.
have hα : 0 < alpha := (@euclidean_unit_ball_volumeE R n).2.
have hp : 0 < p by rewrite ltr0n.
have hp1 : 1 < p by rewrite ltr1n.
have hQ : 0 < 1-p^-1 by rewrite subr_gt0 invf_lt1.
have hRad : real_power (r^+n) (1-p^-1) = r^+j.+1.
  rewrite -(@real_power_natural_exponent R r n (ltW hr))
    (@real_power_positive_iterate R r p (1-p^-1) (ltW hr) hp hQ).
  have e : p*(1-p^-1) = (j.+1%:R : R).
    rewrite mulrBr mulr1 mulfV ?gt_eqF //.
    have eSucc : p = (j.+1%:R : R)+1 by rewrite -[j.+2]addn1 natrD natr1.
    rewrite eSucc; ring.
  by rewrite e real_power_natural_exponent ?ltW.
have eA : real_power alpha (1-p^-1) = alpha / real_power alpha p^-1.
  have ha := lt0r_neq0 (@real_power_strictly_positive R alpha p^-1 hα).
  have eProd : real_power alpha (1-p^-1)*real_power alpha p^-1 = alpha.
    by rewrite -(@real_power_add_exponents_positive R alpha (1-p^-1) p^-1 hα)
      subrK (real_power_one_exponent (ltW hα)).
  have h := congr1 (fun t : R => t / real_power alpha p^-1) eProd.
  by rewrite -mulrA mulfV // mulr1 in h.
rewrite (@real_power_product R alpha (r^+n) (1-p^-1) (ltW hα) (exprn_ge0 _ (ltW hr)))
  hRad eA /subgraph_critical_ball_coefficient real_power_division //.
ring.
Qed.

(** Source for [subgraph_critical_density_ball_integral]: the
    estimate on every ball in the critical example of Federer
    4.5.15, p. 511, using Hölder's inequality, 2.4.14, p. 88,
    and the closed-ball volume of 2.7.16, p. 135. *)
Theorem subgraph_critical_density_ball_integral (g : X -> R) (I : R) :
  (forall x, 0 <= g x) ->
  @is_measure_measurable_function R X RT mu (total_scalar_function g) ->
  0 <= I -> is_measure_integral mu (real_total_integrand (fun x => (g x)^+n)) I%:E ->
  forall (y : X) (r : R), 0 < r ->
  exists c : R,
    is_measure_subset_integral mu (metric_closed_ball y r) (real_total_integrand g) c%:E /\
    c <= subgraph_critical_ball_coefficient I * alpha * r^+j.+1.
Proof.
move=> hg hMeas hI hPow y r hr.
have hp1 : 1 < p by rewrite ltr1n.
have hq0 : 0 < 1-p^-1 by rewrite subr_gt0 invf_lt1.
have hq1 : 1-p^-1 <= 1 by rewrite lerBlDr lerDl invr_ge0; exact: ltW (lt_trans ltr01 hp1).
pose q := (1-p^-1)^-1.
have hq : 1 <= q by rewrite /q -div1r ler_pdivlMr ?mul1r.
have hpq : p^-1 + q^-1 = 1 by rewrite /q invrK addrC subrK.
have hP : is_measure_integral mu
    (partial_norm_power (fun z : R => `|z|) p (total_scalar_function g)) I%:E.
  apply: (measure_integral_graph_equivalent _ hPow)=> x z.
  rewrite real_total_integrand_graph.
  have ex : real_power `|g x| p = (g x)^+n.
    by rewrite (ger0_norm (hg x)) real_power_natural_exponent.
  split.
  - move=> hz; exists (g x); split; first reflexivity.
    by rewrite ex.
  - move=> [a [ha hz]]; have e : g x = a := ha.
    by rewrite -e ex in hz.
have hLp := @measure_lp_norm_of_integral R X R^o (fun z : R => `|z|)
  (@scalar_absolute_value_norm R) mu p (total_scalar_function g) I%:E
  hm (ltW hp1) hMeas hP.
have hNorm : @measure_lp_norm R X R^o mu (fun z : R => `|z|) p
    (total_scalar_function g) = (real_power I p^-1)%:E.
  exact hLp.
have hBall := @euclidean_closed_ball_normalized_volume R n y r (ltW hr).
have hB := euclidean_borel_measurable (closed_borel_set (@metric_closed_ball_closed R X y r)).
have [c [hC hc]] := @measure_holder_on_finite_set R X mu hm p q
  (real_power I p^-1) (alpha*r^+n) g (metric_closed_ball y r)
  (ltW hp1) hq hpq hB hBall hMeas hNorm.
exists c; split=> //.
rewrite /q invrK (@critical_ball_scaling I r hI hr) in hc.
exact: (le_trans (ler_norm c) hc).
Qed.
End SubgraphCriticalBallIntegral.
