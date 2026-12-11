(** Gilbarg and Trudinger (2001), (7.45), p. 164.
    Combine the pointwise mean estimate from Lemma 7.16 with the
    weighted Hölder argument of Lemma 7.12 at exponent p. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric RealNormUP NormMetric
  EuclideanLebesgueDimensions EuclideanBallVolume RealPower RealPowerSuccessor ConjugateExponents
  MeasureUP MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialExtendedOrderLoci MeasurableFunctionUP MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralComparison MeasureIntegralUniqueness MeasureNonnegativeIntegral
  MeasureIntegralScaleLaw MeasureUpperIntegralScale MeasureSummableFiniteValues
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral RealTotalCharacteristicBounds RestrictedIntegralIdentity
  SummableRealFunctionUP VectorDaniellPairingMeasurability
  ProductMeasure PartialProductSections ParameterizedIntegral ParameterizedIntegralUP
  TotalScalarLpUP.
From GT2001 Require Import PotentialKernel PotentialLone PotentialLpHolder.
From GT2001 Require Import PotentialMeanPoincareLone.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanPoincareLp.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Variables (c : T) (r p : R).
Local Notation U := [set x : T | N (x-c) < r].
Local Notation v := (omega * r^+n).
Local Notation M := ((2*r)^+n / (n%:R*v)).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation nu := (product_measure hm hm).
Local Notation K x y := (real_power (N (x-y)) (1-n%:R)).
Local Notation C := ((n%:R * omega) * real_power (v/omega) (n%:R)^-1).
Local Notation q := (finite_conjugate_exponent p).
Variables (f u : T -> R) (G : T -> T -> R).
Local Notation pow s := (real_power `|s| p).
Local Notation J := (real_total_integrand (fun z : T*T => pow (f z.2) * K z.1 z.2)).
Local Notation Int h a := (is_measure_integral mu (real_total_integrand h) a%:E).
Local Notation Meas h := (@is_measure_measurable_function R T
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)] mu
  (total_scalar_function h)).
Local Notation W := (parameterized_integral mu (partial_product_vertical_section J)).

(** Source for [gt_7_45_mean_lp_from_potential]: GT, (7.45).
    The input u is the difference of the function from its ball mean.
    Lemma 7.16 bounds its absolute value by M times the potential. *)
Theorem gt_7_45_mean_lp_from_potential (a : R) :
  (0 < n)%N -> 0 < r -> 1 < p -> measure_measurable Leb U -> Leb U = v%:E ->
  Int (fun y : T => pow (f y)) a -> is_measure_measurable_function nu J ->
  is_measure_measurable_function mu (real_total_integrand (fun x : T => pow (u x))) ->
  (forall x b, U x ->
    is_measure_subset_integral Leb U (real_total_integrand (fun y => f y*K x y)) b%:E ->
    `|u x| <= M*b) ->
  (forall x, U x -> Meas (fun y : T => real_power (K x y) q^-1)) ->
  (forall x, U x -> Meas (fun y : T => real_power (K x y) p^-1 * f y)) ->
  exists b : R, Int (fun x : T => pow (u x)) b /\
    0 <= b <= real_power ((2:R)^+n*r) p * a.
Proof.
move=> hn hr hp hU hVol hf hJ hu hCompare hRoot hWeighted.
have ho := (euclidean_unit_ball_volumeE R n).2.
have hv : 0 < v by rewrite mulr_gt0 // exprn_gt0.
have hnR : (0 : R) < n%:R by rewrite ltr0n.
have h2r : 0 < 2*r by rewrite mulr_gt0 ?ltr0n.
have hM : 0 < M := divr_gt0 (exprn_gt0 n h2r) (mulr_gt0 hnR hv).
have hp0 : 0 < p := lt_trans ltr01 hp.
have hq0 : 0 < q := lt_trans ltr01 (finite_conjugate_exponent_strict hp).
have hpq : 0 < p * q^-1 by rewrite mulr_gt0 // invr_gt0.
have [b [hW /andP [hb0 hb]]] := @gt_7_12_order_one_lone R n U v
  (fun y : T => pow (f y)) a hn hv hU hVol (fun _ => real_power_nonnegative _ _) hf hJ.
have hC : 0 < C.
  apply: mulr_gt0 (mulr_gt0 hnR ho) _.
  apply: real_power_strictly_positive; by rewrite divr_gt0.
pose d := real_power C (p * q^-1).
pose tM := real_power M p.
have hMP : 0 < tM := real_power_strictly_positive _ hM.
have hd : 0 < d := real_power_strictly_positive _ hC.
have hMd : 0 < tM*d := mulr_gt0 hMP hd.
pose V := partial_extended_function_scale (tM*d) W.
have hV := @measure_integral_positive_scale R T mu hm (tM*d) W b%:E hMd hW.
rewrite -EFinM in hV.
have hFinite := @measure_summable_finite_almost R T mu hm W (ex_intro _ b hW).
have hDomain : measure_almost_everywhere mu U.
  exact: (@measure_restrict_outside_null R T Leb hLeb U (~` U) (fun _ hz => hz)).
have hAE := measure_almost_everywhere_and hm hDomain hFinite.
have hKernel x : exists z : R, Int (fun y : T => K x y) z /\ 0 <= z <= C.
  have hMuN : is_true ((0 < (1:R)) && ((1:R) <= n%:R)) by rewrite ltr01 ler1n.
  have [z [hz hBound]] := @gt_7_32_kernel_bound R n 1 v U x hn hMuN hv hU hVol.
  have hI0 := (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hU).2 hz.
  have hEq : (fun y : T => real_power (N (y-x)) (1-n%:R)) = (fun y : T => K x y).
    by apply: funext=> y; rewrite -opprB inner_normN.
  rewrite hEq in hI0.
  exists z; split=> //; apply/andP; split.
  - have hNonneg := @real_total_nonnegative_almost R T mu hm (fun y : T => K x y)
      (fun _ => real_power_nonnegative _ _).
    have [hP hP0] := @nonnegative_measurable_function_integral R T mu hm _ hI0.1 hNonneg.
    by move: hP0; rewrite (measure_integral_unique hP hI0) lee_fin.
  - by rewrite invr1 mul1r div1r in hBound.
have hLe : measure_almost_everywhere mu
    (partial_extended_le_locus (real_total_integrand (fun x : T => pow (u x))) V).
  apply: (measure_almost_everywhere_mono hm _ hAE)=> x [hx [w [hWv hFin]]].
  pose t := fine w.
  have hWt : partial_function_graph W x t%:E by rewrite /t fineK.
  have hWt' := (parameterized_integral_specification mu (partial_product_vertical_section J) x t%:E).1 hWt.
  have hT : Int (fun y : T => K x y * pow (f y)) t.
    apply: (measure_integral_graph_equivalent _ hWt')=> y s.
    change (partial_function_graph (real_total_integrand (fun z : T => pow (f z) * K x z)) y s <->
      partial_function_graph (real_total_integrand (fun z : T => K x z * pow (f z))) y s).
    by rewrite !real_total_integrand_graph mulrC.
  have hT0 : 0 <= t.
    have hPos := @real_total_nonnegative_almost R T mu hm (fun y : T => K x y * pow (f y))
      (fun y => mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _)).
    have [hP hP0] := @nonnegative_measurable_function_integral R T mu hm _ hT.1 hPos.
    by move: hP0; rewrite (measure_integral_unique hP hT) lee_fin.
  have [z [hz /andP [hz0 hzC]]] := hKernel x.
  have [j [hj hJb]] := @gt_7_12_order_one_lp_pointwise R T mu hm p
    (fun y : T => K x y) f z t hp (fun _ => real_power_nonnegative _ _) hz0 hT0
    (@hRoot x hx) (@hWeighted x hx) hz hT.
  have hj' : Int (fun y : T => f y*K x y) j.
    apply: (measure_integral_graph_equivalent _ hj)=> y s.
    by rewrite !real_total_integrand_graph mulrC.
  have hSub := (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hU).1 hj'.
  have hAbs := hCompare x j hx hSub.
  have hj0 : 0 <= j.
    have h := le_trans (normr_ge0 (u x)) hAbs.
    have hMj : M*0 <= M*j by rewrite mulr0.
    by move: hMj; rewrite (ler_pM2l hM).
  have hUpper : pow (u x) <= tM*d*t.
    apply: le_trans (real_power_monotone (normr_ge0 (u x)) hAbs hp0) _.
    have hPj : real_power j p <= d*t.
      rewrite (ger0_norm hj0) in hJb.
      apply: le_trans hJb _.
      exact: (@ler_wpM2r R t hT0 _ _ (real_power_monotone hz0 hzC hpq)).
    rewrite (@real_power_product R M j p (ltW hM) hj0).
    change (tM*real_power j p <= tM*d*t).
    rewrite -[tM*d*t]mulrA.
    exact: (@ler_wpM2l R tM (ltW hMP) _ _ hPj).
  exists (pow (u x))%:E, (tM*d*t)%:E; split; first by apply/real_total_integrand_graph.
  split; last by rewrite lee_fin.
  exists t%:E; split; first exact: hWt.
  by rewrite -EFinM.
have hPos := @real_total_nonnegative_almost R T mu hm (fun x : T => pow (u x))
  (fun _ => real_power_nonnegative _ _).
have [hI hI0] := @nonnegative_measurable_function_integral R T mu hm _ hu hPos.
pose j := measure_lower_integral mu (real_total_integrand (fun x : T => pow (u x))).
have hUp := @measure_integral_monotone R T mu hm _ _ j (tM*d*b)%:E hI hV hLe.
have hj : j \is a fin_num.
  rewrite (ge0_fin_numE hI0); exact: le_lt_trans hUp (ltry _).
exists (fine j); rewrite fineK //.
split; first exact: hI.
apply/andP; split; first by rewrite -lee_fin fineK.
have hExp : p * q^-1 + 1 = p.
  have hfE := finite_conjugate_exponent_reciprocals hp.
  have hpE : p * p^-1 = 1 by rewrite mulfV ?gt_eqF.
  by rewrite -{1}hpE -mulrDr addrC hfE mulr1.
have hScale : d * C = real_power C p.
  have hC1 : real_power C 1 = C := real_power_one_exponent (ltW hC).
  exact: (esym (trans_eq (congr1 (real_power C) (esym hExp))
    (trans_eq (real_power_add_exponents_positive (p * q^-1) 1 hC) (congr1 (fun t => d*t) hC1)))).
have hFinal : tM*d*b <= real_power ((2:R)^+n*r) p*a.
  have h := @ler_wpM2l R (tM*d) (ltW hMd) _ _ hb.
  have hFac0 : (tM*d)*(C*a) = (tM*(d*C))*a by ring.
  have hFac : (tM*d)*(C*a) = real_power ((2:R)^+n*r) p*a.
    rewrite hFac0 hScale /tM -(@real_power_product R M C p (ltW hM) (ltW hC)).
    by rewrite (gt_7_45_ball_potential_factor hn hr).
  by rewrite hFac in h.
rewrite -lee_fin fineK //.
have hFinalE : ((tM*d*b)%:E <= (real_power ((2:R)^+n*r) p*a)%:E)%E.
  by rewrite lee_fin.
exact: le_trans hUp hFinalE.
Qed.
End MeanPoincareLp.
