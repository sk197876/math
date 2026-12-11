(** Giusti (2003), Theorem 3.8, p. 93. After the change of
    variables w=x+t(z-x), Hölder's inequality on the image
    ball leaves precisely the time power t^(-n/p). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerOwnNormTopology EuclideanBallVolume ClassOneWeakHarmonic CoveringFamilyUP MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralGraphEquivalence SummableRealFunctionUP PartialFunctionUP PartialFunctionPrecomposition
  RestrictedIntegralIdentity MeasureSubsetIntegral PartialFunctionBasic PartialZeroExtension
  RealPower RealPowerNaturalHausdorff RealPowerContinuity RealPowerSuccessor
  ConjugateExponents LpConjugatePair
  TotalScalarLpUP TotalScalarLpFiniteSeminorm SobolevBallDilation AffineDilation.
From GT2001 Require Import MollificationLpRestriction PotentialMorreyMollification.
From Giusti2003 Require Import SobolevMorreyVolumeHolder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma giusti_3_8_centered_dilation (R : realType) (m : nat) (x z : R_n R m) (t : R) :
  @affine_dilation R (R_n R m) x t z = x+t*:(z-x).
Proof.
rewrite /affine_dilation scalerBl scale1r scalerBr addrA.
by rewrite (addrAC x (t*:z) (-(t*:x))).
Qed.

Section SobolevMorreyDilation.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variable p : R.
Hypothesis hp : 1 < p.
Local Notation q := (finite_conjugate_exponent p).

Local Lemma giusti_3_8_volume_time_power t v : 0 < t -> 0 <= v ->
  (t^+m)^-1 * real_power (v*t^+m) q^-1 = real_power v q^-1 * real_power t (-m%:R/p).
Proof.
move=> ht hv.
have ht0 := ltW ht.
have eInv : (t^+m)^-1 = real_power t (-m%:R).
  by rewrite real_power_negative_exponent // real_power_natural_exponent.
have eIt : real_power (t^+m) q^-1 = real_power t (m%:R*q^-1).
  have hQ : 0 < q^-1 by rewrite invr_gt0; exact: lt_trans ltr01 (finite_conjugate_exponent_strict hp).
  case: m=> [|d]; first by rewrite expr0 mul0r real_power_zero_exponent real_power_one_base.
  by rewrite -(@real_power_natural_exponent R t d.+1 ht0) real_power_positive_iterate ?ltr0n.
rewrite real_power_product ?exprn_ge0 // eInv eIt mulrCA -real_power_add_exponents_positive //.
congr (_*real_power _ _).
have e : q^-1 = 1-p^-1.
  have h := finite_conjugate_exponent_reciprocals hp.
  by rewrite -h addrAC subrr add0r.
by rewrite e; ring.
Qed.

Theorem giusti_3_8_dilated_ball_holder (x : E) (d t : R) (g : E -> R) :
  0 < d -> 0 < t -> total_scalar_lp Leb p%:E g ->
  let U := [set y : E | NX (y-x)<d] in
  exists a, is_measure_integral (measure_restrict Leb U)
    (real_total_integrand (fun z => g (x+t*:(z-x)))) a%:E /\
    `|a| <= (real_power (omega*d^+m) q^-1*finite_total_scalar_lp_norm Leb p%:E g)*real_power t (-m%:R/p).
Proof.
move=> hd ht hg U.
pose V : set E := [set y | NX (y-x)<t*d].
pose v := omega*(t*d)^+m.
have hdT := mulr_gt0 ht hd.
have hOmega := (@euclidean_unit_ball_volumeE R m).2.
have hv : 0 <= v := mulr_ge0 (ltW hOmega) (exprn_ge0 _ (ltW hdT)).
have hV0 := @gt_ball_lebesgue_measurable R m x (t*d).
have hU0 := @gt_ball_lebesgue_measurable R m x d.
have hVmass : (measure_restrict Leb V) setT = v%:E.
  rewrite /measure_restrict setIT /V.
  have e : [set y : E | NX (y-x)<t*d] = metric_open_ball x (t*d).
    by apply/seteqP; split=> z; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
  rewrite e; exact: (@elliptic_open_ball_measure R m x (t*d) hdT).
have [hgV hNr] := @gt_7_2_restriction_lp_bound R E Leb hLeb p (ltW hp) V hV0 g hg.
have [b [hb hB]] := @giusti_3_8_holder_against_constant_one R E (measure_restrict Leb V)
  (measure_restrict_is_measure hLeb V) p hp g v hv hVmass hgV.
have hSub := (@restricted_integral_zero_extension_iff R E Leb hLeb V _ b%:E hV0).1 hb.
have h := @sobolev_ball_dilation_integral R m x d t (real_total_integrand g) b%:E ht hSub.
rewrite -EFinM in h.
have hi : is_measure_subset_integral Leb U (real_total_integrand (fun z => g (x+t*:(z-x)))) ((t^+m)^-1*b)%:E.
  apply: (measure_integral_graph_equivalent _ h)=> z w.
  rewrite !partial_function_zero_extension_graph.
  change (((U z /\ partial_function_graph (real_total_integrand g) (@affine_dilation R (R_n R m) x t z) w) \/
    (~ U z /\ w=0%E)) <->
    ((U z /\ partial_function_graph (real_total_integrand (fun y => g (x+t*:(y-x)))) z w) \/ (~ U z /\ w=0%E))).
  by rewrite giusti_3_8_centered_dilation !real_total_integrand_graph.
exists ((t^+m)^-1*b); split.
- exact: (@restricted_integral_zero_extension_iff R E Leb hLeb U _ _ hU0).2 hi.
have hS : 0 <= (t^+m)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
rewrite normrM (ger0_norm hS).
have hPow := real_power_nonnegative v q^-1.
apply: le_trans (@ler_wpM2l R _ hS _ _ (le_trans hB (@ler_wpM2l R _ hPow _ _ hNr))) _.
rewrite mulrA /v exprMn [omega*(t^+m*d^+m)]mulrCA [t^+m*(omega*d^+m)]mulrC.
have hVol0 : 0 <= omega*d^+m := mulr_ge0 (ltW hOmega) (exprn_ge0 _ (ltW hd)).
by rewrite (@giusti_3_8_volume_time_power t (omega*d^+m) ht hVol0) mulrAC lexx.
Qed.
End SobolevMorreyDilation.
