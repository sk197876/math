(** Gilbarg and Trudinger (2001), Lemma 7.12, pp. 159–160.
    The pointwise Hölder estimate for the kernel of order one.
    This is the q-output infinity case used in Theorem 7.17. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanLebesgueTranslation EuclideanAdditiveGroup RealNormUP NormMetric
  RealPower ExtendedPositivePower ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialFunctionPrecomposition PartialNormPower MeasureUP MeasureBasic
  MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral MeasureHolder
  MeasureLpNorm MeasureRealLpMembership TotalScalarLpUP TotalScalarPairing
  RestrictedIntegralIdentity RestrictedFunctionMeasurability
  MeasureIntegralGraphEquivalence MeasurableFunctionUP MeasurableGraphEquivalence
  SummableRealNormed EssentialKernelPowerMeasurability
  PushforwardMeasurabilityTransfer SummableRealFunctionUP
  MeasureNonnegativeLowerIntegral MeasureIntegralBounds MeasureIntegralUniqueness.
From GT2001 Require Import PotentialKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialHolder.
Variable R : realType.
Variable n : nat.
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation N := (inner_norm hX).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Local Notation NS := (fun z : R => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).

(** Source for [gt_7_12_order_one_pointwise]: Hölder's inequality
    at the fixed point x in the proof of Lemma 7.12. Here q is the
    conjugate exponent of p. The hypothesis (n-1)q<n is exactly
    the local summability condition for the powered kernel. *)
Theorem gt_7_12_order_one_pointwise (p q v : R) (A : set T) (x : T) (f : T -> R) :
  (0 < n)%N -> 1 <= q -> (p^-1 + q^-1 = 1)%R -> (n%:R-1)*q < n%:R ->
  0 < v -> measure_measurable Leb A -> Leb A = v%:E ->
  let mu := measure_restrict Leb A in
  let eta := n%:R + (1-n%:R)*q in
  total_scalar_lp mu p%:E f ->
  exists d : R,
    is_measure_subset_integral Leb A
      (real_total_integrand (fun y => f y * real_power (N (y-x)) (1-n%:R))) d%:E /\
    (`|d|%:E <= total_scalar_lp_norm mu p%:E f *
      (real_power ((n%:R * omega) * (eta^-1 * real_power (v/omega) (eta/n%:R))) q^-1)%:E)%E.
Proof.
move=> hn hq hConj hExp hv hA hVol mu eta hf.
pose k y := real_power (N (y-x)) (1-n%:R).
pose C := (n%:R * omega) * (eta^-1 * real_power (v/omega) (eta/n%:R)).
have hmu := measure_restrict_is_measure hLeb A.
have hK0 := @essential_kernel_radial_power_measurable R n (1-n%:R).
pose tau := @euclidean_translation R n (-x).
have hTau : injective tau := can_inj (@euclidean_translationK R n (-x)).
have hPush := @euclidean_lebesgue_translation_pushforward R n (-x).
have hKD : is_measure_measurable_function Leb (real_total_integrand k).
  apply: (@measurable_function_graph_equivalent R T (extended_real_line R) Leb
    (partial_function_precompose tau (real_total_integrand (fun y => real_power (N y) (1-n%:R))))).
  - move=> y z.
    change (partial_function_graph (real_total_integrand
      (fun t => real_power (N t) (1-n%:R))) ((-x)+y) z <->
      partial_function_graph (real_total_integrand k) y z).
    by rewrite !real_total_integrand_graph /k addrC.
  - apply: (measurable_function_pushforward_precompose hTau).
    by rewrite /tau hPush.
have hKR := @measurable_function_for_restricted_measure R T (extended_real_line R)
  Leb hLeb A (real_total_integrand k) hKD.
have hK := @real_integrand_measurable_scalar_norm R T mu hmu k hKR.
have [b [hInt hBound]] := gt_7_12_kernel_power_integral x hn hq hExp hv hA hVol.
have hIR := (@restricted_integral_zero_extension_iff R T Leb hLeb A _ _ hA).2 hInt.
have hPow : is_measure_integral mu
    (partial_norm_power NS q (@total_scalar_function R T k)) b%:E.
  apply: (measure_integral_graph_equivalent _ hIR)=> y z.
  rewrite real_total_integrand_graph; split.
  - move=> hz; exists (k y); split=> //.
    by rewrite (ger0_norm (real_power_nonnegative _ _)).
  - move=> [a [ha hz]]; have e : k y = a := ha.
    by rewrite -e (ger0_norm (real_power_nonnegative _ _)) in hz.
have hNorm := @measure_lp_norm_of_integral R T R^o NS GS mu q _ b%:E hmu hq hK hPow.
change (measure_lp_norm mu NS q (@total_scalar_function R T k) =
  (real_power b q^-1)%:E) in hNorm.
have hLpK := measurable_real_finite_norm_lp hmu hq hK hNorm.
have hLpF := (total_scalar_lp_finite_equivalence hmu p f).1 hf.
have [d [hd [hLe _]]] := holder_inequality_and_equality hmu hConj hLpF hLpK.
exists d; split.
- apply: (@restricted_integral_zero_extension_iff R T Leb hLeb A _ _ hA).1.
  exact: (measure_integral_graph_equivalent (total_scalar_product_integrand_graph f k) hd).
- change (`|d|%:E <= total_scalar_lp_norm mu p%:E f * (real_power C q^-1)%:E)%E.
  rewrite hNorm in hLe.
  apply: le_trans hLe _.
  apply: lee_wpmul2l; first exact: (measure_lp_norm_nonnegative hmu hLpF.1 hLpF.2.1.1).
  rewrite lee_fin.
  have hb : 0 <= b.
    have h := @partial_norm_power_almost_nonnegative R T R^o mu hmu NS q _
      (measurable_function_domain hK).
    have h' := @measure_lower_integral_nonnegative R T mu hmu _ h.
    rewrite (measure_lower_integral_unique (measure_lower_integral_specification _ _) hPow.2.2)
      lee_fin in h'; exact: h'.
  apply: real_power_monotone hb hBound _.
  by rewrite invr_gt0; exact: (lt_le_trans ltr01 hq).
Qed.

End PotentialHolder.
