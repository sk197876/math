(** Gilbarg and Trudinger (2001), Theorem 7.17, pp. 163–164.
    For a class-one field on the ball, apply (7.41) and the
    order-one potential estimate at both points with the same mean. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanLebesgueBoxes
  EuclideanBallVolume InnerNorm InnerMetric InnerNormedTopology InnerNormInequalities
  MetricClosedBalls HilbertFormCompactness RealMetricBackground Hom NormClassOneUP
  TopologicalBorel BorelRegularRestriction EuclideanLebesgueHaar
  MeasureUP MeasureRestriction MeasureIntegralUP SummableRealFunctionUP
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  ConjugateExponents RealPower TotalScalarLpUP TotalScalarLpFiniteSeminorm.
From GT2001 Require Import PotentialGradientLength SobolevClassicalGradient
  PotentialMorreyOscillation PotentialRadialMeasurability PotentialFubiniBounds.
From GT2001 Require Import PotentialMeanEstimate PotentialBallMoments PotentialBoundedMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MorreyBall.
Variables (R : realType) (n : nat) (p r : R).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Local Notation v := (omega * r^+n).
Variable c : T.
Local Notation U := [set y : T | NX (y-c) < r].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation q := (finite_conjugate_exponent p).
Local Notation eta := (n%:R+(1-n%:R)*q).
Local Notation gamma := (1-n%:R/p).
Local Notation C := ((2:R)^+n/(n%:R*omega)).
Local Notation factor := (real_power ((n%:R*omega)*eta^-1) q^-1).
Variable u : T -> R^o.
Variable D : T -> Hom T R^o.
Local Notation f := (fun y : T => NX (@gt_classical_gradient R n D y)).
Local Notation len := (finite_total_scalar_lp_norm mu p%:E f).

Theorem gt_7_17_class_one_ball_oscillation :
  (0 < n)%N -> n%:R < p -> 0 < r ->
  is_norm_class_one_field NX NS setT u D ->
  total_scalar_lp mu p%:E f /\
  forall x y, U x -> U y ->
    `|u x-u y| <= (2*C*factor)*real_power r gamma*len.
Proof.
move=> hn hp hr hD.
have hU : borel_set U.
  have e : U = [set y : T | mdist c y < r].
    by apply/seteqP; split=> z /=; rewrite inner_metric_distanceE -opprB inner_normN.
  by rewrite e; apply: open_borel_set; exact: metric_open_ball_open.
have hVol : Leb U = v%:E.
  have e : U = [set y : T | `|y-c| < r].
    by apply/seteqP; split=> z /=; rewrite inner_norm_topologyE.
  by rewrite e; exact: euclidean_ball_measure.
have hMass : mu setT = v%:E by rewrite /measure_restrict setIT.
have hv : 0 < v by rewrite mulr_gt0 ?exprn_gt0 //; exact: (euclidean_unit_ball_volumeE R n).2.
have hUM := euclidean_borel_measurable hU.
have hReg := @borel_regular_restrict_borel R T Leb hLeb (@euclidean_lebesgue_borel_regular R n) U hU.
have hAE := @measure_restrict_almost_everywhere_set R T Leb hLeb U.
have [M [_ hM]] := @gt_7_17_value_bound R n u D hD c r.
have hUB : measure_almost_everywhere mu [set z | `|u z| <= M].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> z hz.
  exact: hM z (ltW hz).
have hUMeas := @gt_7_14_borel_integrand R T mu hm hReg u (@gt_7_17_value_borel R n u D hD).
have [a hA] := @gt_finite_real_integral_of_bound R T mu hm u v M hMass hUMeas hUB.
have [B [_ hB]] := @gt_7_17_gradient_length_bound_on_ball R n u D hD c r.
have hFB := @gt_7_14_gradient_length_borel R n D u hD.
have hF0 z : 0 <= f z := inner_norm_nonnegative hX _.
have hGood : measure_almost_everywhere mu [set z | `|f z| <= B].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> z hz.
  change (`|f z| <= B).
  by rewrite (ger0_norm (hF0 z)); exact: hB z (ltW hz).
have hp1 : 1 <= p.
  apply: le_trans _ (ltW hp); by rewrite ler1n.
have [_ [_ hF]] := @gt_7_44_borel_essentially_bounded_moment R T mu hm hReg v p hMass hp1 f B hFB hGood.
split=> //.
apply: (@gt_7_17_ball_oscillation_of_mean_potential R n p r U u f (a/v) hn hp hr hUM hVol hF).
move=> x b hx hb.
have hbnd := (@gt_7_16_ball_mean_potential R n x c r u D f v a b B hn hr hv hU hx hD
  hFB hF0 (fun z hz => hB z (ltW hz))
  (fun y z _ => @gt_7_14_gradient_length_bound R n D y z) hMass hA hb).
apply: le_trans hbnd _.
have hCoeff : 0 <= (2*r)^+n/(n%:R*v).
  exact: divr_ge0 (exprn_ge0 _ (mulr_ge0 (@ler0n R 2) (ltW hr)))
    (mulr_ge0 (@ler0n R n) (ltW hv)).
exact: (@ler_wpM2l R _ hCoeff b _ (ler_norm b)).
Qed.
End MorreyBall.
