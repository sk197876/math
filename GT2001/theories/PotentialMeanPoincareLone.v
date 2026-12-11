(** Gilbarg and Trudinger (2001), (7.45), p. 164.
    Combine the L1 endpoint of Lemma 7.12 with the estimate from
    Lemma 7.16 on the ball. The ball constant is exactly 2^n r. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions EuclideanBallVolume
  RealPower RealPowerNaturalHausdorff MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureRestrictionSupport PartialFunctionUP PartialExtendedOrderLoci
  MeasurableFunctionUP MeasureIntegralUP MeasureIntegralBounds MeasureIntegralComparison MeasureSubsetIntegral
  RestrictedIntegralIdentity MeasureNonnegativeIntegral MeasureIntegralGraphEquivalence
  MeasureIntegralScaleLaw MeasureUpperIntegralScale MeasureSummableFiniteValues
  RealTotalCharacteristicBounds SummableRealFunctionUP SummableRealArithmetic
  ProductMeasure PartialProductSections ParameterizedIntegral ParameterizedIntegralUP.
From GT2001 Require Import PotentialLone.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanPoincare.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Variables (c : T) (r : R).
Local Notation U := [set x : T | N (x-c) < r].
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation vol := (omega * r^+n).
Local Notation K x y := (real_power (N (x-y)) (1-n%:R)).
Local Notation C := ((n%:R*omega) * real_power (vol/omega) (n%:R)^-1).
Local Notation M := ((2*r)^+n / (n%:R*vol)).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma gt_7_45_ball_potential_factor : (0<n)%N -> 0<r -> M*C = (2:R)^+n*r.
Proof.
move=> hn hr.
have hn' : 0 < (n%:R:R) by rewrite ltr0n.
have hw := (euclidean_unit_ball_volumeE R n).2.
have hd : 0 < n%:R*omega by rewrite mulr_gt0.
have hg : 0 < r^+n by rewrite exprn_gt0.
have hvol : vol/omega = r^+n by rewrite [omega * _]mulrC mulfK ?gt_eqF.
have hrho : real_power (vol/omega) (n%:R)^-1 = r.
  rewrite hvol -(real_power_natural_exponent n (ltW hr)).
  have hni : 0 < (n%:R:R)^-1 by rewrite invr_gt0.
  rewrite (@real_power_positive_iterate R r n%:R (n%:R)^-1 (ltW hr) hn' hni).
  rewrite mulfV ?gt_eqF //.
  exact: real_power_one_exponent (ltW hr).
rewrite hrho exprMn [n%:R * (omega * r^+n)]mulrA invfM.
have hcancel :
    (2:R)^+n * r^+n * ((n%:R*omega)^-1 * (r^+n)^-1) * ((n%:R*omega)*r) =
    ((2:R)^+n*r) * ((n%:R*omega)^-1*(n%:R*omega)) * ((r^+n)^-1*r^+n) by ring.
by rewrite hcancel !mulVf ?gt_eqF // !mulr1.
Qed.

(** Source for [gt_7_45_mean_lone_from_potential]: GT, (7.45), for
    exponent one. The local pointwise comparison is Lemma 7.16. *)
Theorem gt_7_45_mean_lone_from_potential (u f : T -> R) a :
  (0<n)%N -> 0<r -> measure_measurable Leb U -> Leb U = vol%:E ->
  (forall y, 0 <= f y) -> Int f a ->
  is_measure_measurable_function (product_measure hm hm)
    (real_total_integrand (fun z : T*T => f z.2 * K z.1 z.2)) ->
  is_measure_measurable_function mu (real_total_integrand (fun x => `|u x|)) ->
  (forall x b, U x ->
    is_measure_subset_integral Leb U (real_total_integrand (fun y => f y*K x y)) b%:E ->
    `|u x| <= M*b) ->
  exists d : R, Int (fun x => `|u x|) d /\ 0 <= d <= (2:R)^+n*r*a.
Proof.
move=> hn hr hU hVol hf hInt hJ hUabs hCompare.
have ho := (euclidean_unit_ball_volumeE R n).2.
have hv : 0 < vol by rewrite mulr_gt0 // exprn_gt0.
have hnR : (0 : R) < n%:R by rewrite ltr0n.
have h2r : 0 < 2*r by rewrite mulr_gt0 ?ltr0n.
have hM : 0 < M := divr_gt0 (exprn_gt0 n h2r) (mulr_gt0 hnR hv).
pose J := real_total_integrand (fun z : T*T => f z.2 * K z.1 z.2).
pose W := parameterized_integral mu (partial_product_vertical_section J).
have [b [hW /andP [hb0 hb]]] := @gt_7_12_order_one_lone R n U vol f a hn hv hU hVol hf hInt hJ.
have hFinite := @measure_summable_finite_almost R T mu hm W (ex_intro _ b hW).
have hDomain : measure_almost_everywhere mu U.
  exact: (@measure_restrict_outside_null R T Leb hLeb U (~` U) (fun _ hz => hz)).
have hAE := measure_almost_everywhere_and hm hDomain hFinite.
pose V := partial_extended_function_scale M W.
have hV := @measure_integral_positive_scale R T mu hm M W b%:E hM hW.
rewrite -EFinM in hV.
have hLe : measure_almost_everywhere mu
    (partial_extended_le_locus (real_total_integrand (fun x : T => `|u x|)) V).
  apply: (measure_almost_everywhere_mono hm _ hAE)=> x [hx [w [hWv hFin]]].
  pose t := fine w.
  have hWt : partial_function_graph W x t%:E by rewrite /t fineK.
  have hSection := (parameterized_integral_specification mu (partial_product_vertical_section J) x t%:E).1 hWt.
  have hT : Int (fun y : T => f y*K x y) t.
    apply: (measure_integral_graph_equivalent _ hSection)=> y s.
    by [].
  have hSub := (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hU).1 hT.
  exists (`|u x|)%:E,(M*t)%:E; split.
  - by rewrite real_total_integrand_graph.
  - split.
    + exists t%:E; split; first exact hWt.
      by rewrite -EFinM.
    + rewrite lee_fin; exact: hCompare x t hx hSub.
have hPos := @real_total_nonnegative_almost R T mu hm (fun x => `|u x|) (fun _ => normr_ge0 _).
have [hI hI0] := @nonnegative_measurable_function_integral R T mu hm _ hUabs hPos.
have hUpper := @measure_integral_monotone R T mu hm _ _ _ _ hI hV hLe.
have hFin : measure_lower_integral mu (real_total_integrand (fun x => `|u x|)) \is a fin_num.
  rewrite (ge0_fin_numE hI0).
  exact: le_lt_trans hUpper (ltry _).
exists (fine (measure_lower_integral mu (real_total_integrand (fun x => `|u x|)))).
rewrite fineK //; split; first exact hI.
apply/andP; split.
- by rewrite -lee_fin fineK.
- rewrite -lee_fin fineK //.
  apply: le_trans hUpper _.
  rewrite lee_fin.
  have h := @ler_wpM2l R M (ltW hM) _ _ hb.
  have hScale : M*(C*a) = (2:R)^+n*r*a.
    by rewrite mulrA (gt_7_45_ball_potential_factor hn hr).
  by rewrite hScale in h.
Qed.
End MeanPoincare.
