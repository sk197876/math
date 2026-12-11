(** Giusti (2003), section 8.1, pp. 263–264, and Theorem 10.3, p. 352.
    At a fixed step, a tangential difference quotient is bounded in
    quadratic mean on the upper half-space. This bound permits passage
    from smooth approximants to the weak difference-quotient test. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import EuclideanInnerProduct InnerMetric FiniteCoordinates
  EuclideanAdditiveGroup EuclideanLebesgueDimensions RealNormUP NormMetric
  LipschitzUP MeasureUP MeasureRestriction MeasurePushforward PushforwardMeasurabilityTransfer
  PartialFunctionUP PartialFunctionBasic PartialNormPower ExtendedRealOrderTopology
  MeasureIntegralUP MeasurableNormedFunctionUP MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableNormedFunctionUP MeasurableTotalNormedArithmetic SeparableTargetNormedMeasurability
  VectorDaniellHypotheses SummableRealFunctionUP SummableRealArithmetic
  VectorDaniellPairingMeasurability MeasurableNormPower RealPower RealPowerContinuity
  RealPowerSumBound DifferenceQuotientBasics.
From Giusti2003 Require Import TangentialDifferenceIntegration.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HalfSpaceSquareBound.
Variables (R : realType) (n : nat) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Hypothesis hSep : is_separable_normed_space hN.
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n.+1)).
Local Notation T := (real_norm_metric_space hN).
Local Notation normal := (@coordinate_head R n).
Local Notation U := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Local Notation mu := (measure_restrict Leb U).
Local Notation hMu := (measure_restrict_is_measure hLeb U).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable e : E.
Hypothesis hE : normal e = 0.
Variable t : R.
Local Notation shift := (@euclidean_translation R n.+1 (t*:e)).

Lemma giusti_8_1_tangential_difference_measurable (u : E -> W) :
  is_measure_measurable_function mu (partial_function_total (u : E -> T)) ->
  is_measurable_normed_function mu (partial_function_total (difference_quotient_dir u e t : E -> T)).
Proof.
move=> hu.
pose v x := (u (shift x) : T).
have hm := @giusti_8_5_tangential_half_space_measure R n e hE t.
have huP : is_measure_measurable_function (measure_pushforward shift mu)
    (partial_function_total (u : E -> T)) by rewrite hm.
have hShift := @measurable_function_pushforward_precompose R E E T shift mu
  (partial_function_total (u : E -> T)) (can_inj (@euclidean_translationK R n.+1 (t*:e))) huP.
have hv : is_measure_measurable_function mu (partial_function_total v).
  apply: (@measurable_function_graph_equivalent R E T mu _ _ _ hShift)=> x y.
  exact: iff_refl.
have [D [hCount hDense]] := hSep.
have hMeas w := @separable_target_measurable_normed R E W N hN D mu hMu w hCount hDense.
have huN := hMeas _ hu.
have hvN := hMeas _ hv.
have hNeg := @measurable_normed_total_scale R E W N hN mu hMu (-1) u huN.
have hSub := @measurable_normed_total_add R E W N hN mu hMu v _ hvN hNeg.
have hQuot := @measurable_normed_total_scale R E W N hN mu hMu t^-1 _ hSub.
have eD : (fun x : E => (t^-1 *: (v x + (-1) *: u x) : T)) = difference_quotient_dir u e t.
  by apply: funext=> x; rewrite /difference_quotient_dir /v /euclidean_translation scaleN1r [t*:e+x]addrC.
by rewrite eD in hQuot.
Qed.

Theorem giusti_8_1_tangential_difference_square_bound (u : E -> W) b :
  is_measure_measurable_function mu (partial_function_total (u : E -> T)) ->
  Int (fun x => (N (u x))^+2) b ->
  exists c : R, Int (fun x => (N (difference_quotient_dir u e t x))^+2) c /\
    `|c| <= 8*(t^-1)^+2*b.
Proof.
move=> hu hb.
have hQuot := @giusti_8_1_tangential_difference_measurable u hu.
pose v x := (u (shift x) : T).
have hExp := @measurable_norm_positive_power R E W N hN mu hMu 2 _ (@ltr0n R 2) hQuot.1.
pose F x := (N (difference_quotient_dir u e t x))^+2.
have hF : is_measure_measurable_function mu (real_total_integrand F).
  apply: (@measurable_function_graph_equivalent R E (extended_real_line R) mu _ _ _ hExp)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  change ((exists w : W, difference_quotient_dir u e t x = w /\ (real_power (N w) 2)%:E = z) <->
    (F x)%:E = z).
  have eqPow := @real_power_two R (N (difference_quotient_dir u e t x))
    (real_seminorm_nonnegative hN.1 _).
  split.
  - move=> [w [<- hw]]; by rewrite eqPow in hw.
  move=> hz; exists (difference_quotient_dir u e t x); split=> //.
  by rewrite eqPow.
have hvI := @giusti_8_1_tangential_translate_integral R n e hE t (fun x => (N (u x))^+2) b hb.
pose G x := (4*(t^-1)^+2) * ((N (v x))^+2+(N (u x))^+2).
have hG : Int G ((4*(t^-1)^+2)*(b+b)).
  exact: (@real_total_integral_scale R E mu hMu _ _ _ (real_total_integral_add hMu hvI hb)).
have hDom x : `|F x| <= G x.
  have eS : `|t^-1| ^+2 = (t^-1)^+2 by rewrite -normrX (ger0_norm (sqr_ge0 _)).
  have eG : G x = (t^-1)^+2 * (4*((N (v x))^+2+(N (u x))^+2)) by rewrite /G; ring.
  rewrite /F (ger0_norm (sqr_ge0 _)) /difference_quotient_dir (real_seminorm_scale hN.1) exprMn eS eG.
  apply: ler_wpM2l; first exact: sqr_ge0.
  have h := @norm_sum_power_bound R W N hN 2 (v x) (-u x) (@ltr0n R 2).
  have eShift : v x = u (x+t*:e) by rewrite /v /euclidean_translation addrC.
  have eNeg : N (-u x) = N (u x) := real_seminorm_negate hN.1 _.
  rewrite eNeg !real_power_two ?(real_seminorm_nonnegative hN.1) ?ler0n // in h.
  rewrite -eShift.
  have eFour : (2:R)^+2 = 4 by ring.
  by rewrite eFour in h.
have [c [hc hB]] := @real_total_dominated_integral R E mu hMu _ _ _ hF hG hDom.
exists c; split=> //.
have eB : 8*(t^-1)^+2*b = (4*(t^-1)^+2)*(b+b) by ring.
by rewrite eB.
Qed.
End HalfSpaceSquareBound.
