(** Gilbarg and Trudinger (2001), Lemma 7.12, p. 160.
    Integrate the weighted Hölder bound in (7.34) for q = p. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import EuclideanInnerProduct InnerNorm InnerMetric RealNormUP NormMetric
  EuclideanLebesgueDimensions EuclideanBallVolume RealPower RealPowerSuccessor ConjugateExponents
  MeasureUP MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionUP PartialExtendedOrderLoci MeasurableFunctionUP MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralComparison MeasureIntegralUniqueness MeasureNonnegativeIntegral
  MeasureIntegralScaleLaw MeasureUpperIntegralScale MeasureSummableFiniteValues
  MeasureIntegralGraphEquivalence RealTotalCharacteristicBounds RestrictedIntegralIdentity
  SummableRealFunctionUP VectorDaniellPairingMeasurability
  ProductMeasure PartialProductSections ParameterizedIntegral ParameterizedIntegralUP
  TotalScalarLpUP.
From GT2001 Require Import PotentialKernel PotentialLone PotentialLpHolder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialLpIntegral.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Variables (U : set T) (v p : R).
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

Theorem gt_7_12_order_one_lp_bound (a : R) :
  (0 < n)%N -> 0 < v -> 1 < p -> measure_measurable Leb U -> Leb U = v%:E ->
  Int (fun y : T => pow (f y)) a -> is_measure_measurable_function nu J ->
  is_measure_measurable_function mu (real_total_integrand (fun x : T => pow (u x))) ->
  (forall x y, `|G x y| <= K x y * f y) ->
  (forall x, U x -> Int (G x) (u x)) ->
  (forall x, U x -> Meas (fun y : T => real_power (K x y) q^-1)) ->
  (forall x, U x -> Meas (fun y : T => real_power (K x y) p^-1 * f y)) ->
  exists b : R, Int (fun x : T => pow (u x)) b /\ 0 <= b <= real_power C p * a.
Proof.
move=> hn hv hp hU hVol hf hJ hu hG hRep hRoot hWeighted.
have hp0 : 0 < p := lt_trans ltr01 hp.
have hq0 : 0 < q := lt_trans ltr01 (finite_conjugate_exponent_strict hp).
have hpq : 0 < p * q^-1 by rewrite mulr_gt0 // invr_gt0.
have [b [hW /andP [hb0 hb]]] := @gt_7_12_order_one_lone R n U v
  (fun y : T => pow (f y)) a hn hv hU hVol (fun _ => real_power_nonnegative _ _) hf hJ.
have hC : 0 < C.
  have ho := (euclidean_unit_ball_volumeE R n).2.
  have hnR : (0 < n%:R :> R) by rewrite ltr0n.
  apply: mulr_gt0 (mulr_gt0 hnR ho) _.
  apply: real_power_strictly_positive; by rewrite divr_gt0.
pose d := real_power C (p * q^-1).
have hd : 0 < d := real_power_strictly_positive _ hC.
pose V := partial_extended_function_scale d W.
have hV := @measure_integral_positive_scale R T mu hm d W b%:E hd hW.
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
  have hR := @hRep x hx.
  have [r [hr hAbs]] := @real_total_dominated_integral R T mu hm
    (G x) (fun y : T => K x y * f y) j hR.1 hj (hG x).
  have er : r = u x := EFin_inj (measure_integral_unique hr hR).
  have hj0 : 0 <= j := le_trans (normr_ge0 r) hAbs.
  have hUpper : pow (u x) <= d*t.
    rewrite -er.
    apply: le_trans (real_power_monotone (normr_ge0 r) hAbs hp0) _.
    rewrite (ger0_norm hj0) in hJb.
    apply: le_trans hJb _.
    exact: (@ler_wpM2r R t hT0 _ _ (real_power_monotone hz0 hzC hpq)).
  exists (pow (u x))%:E, (d*t)%:E; split; first by apply/real_total_integrand_graph.
  split; last by rewrite lee_fin.
  exists t%:E; split; first exact: hWt.
  by rewrite -EFinM.
have hPos := @real_total_nonnegative_almost R T mu hm (fun x : T => pow (u x))
  (fun _ => real_power_nonnegative _ _).
have [hI hI0] := @nonnegative_measurable_function_integral R T mu hm _ hu hPos.
pose j := measure_lower_integral mu (real_total_integrand (fun x : T => pow (u x))).
have hUp := @measure_integral_monotone R T mu hm _ _ j (d*b)%:E hI hV hLe.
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
have hFinal : d*b <= real_power C p*a.
  rewrite -hScale -mulrA.
  exact: (@ler_wpM2l R d (ltW hd) _ _ hb).
rewrite -lee_fin fineK //.
have hFinalE : ((d*b)%:E <= (real_power C p*a)%:E)%E by rewrite lee_fin.
exact: le_trans hUp hFinalE.
Qed.
End PotentialLpIntegral.
