(** Grafakos (2014), Example 2.2.9, p. 109.
    The integral of the horizontal derivative is zero. Apply
    the fundamental theorem on finite segments and pass to
    the limit using the Gaussian bound at both endpoints. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealMetricBackground RealNormUP NormClassOneUP
  NormDifferentialUP NormHigherCurveDerivativeUP NormOpenDomainLaws
  LebesgueScalarMeasure EuclideanLebesgueBoxes
  MeasureIntegralUP MeasureUP MeasureSubsetIntegral SummableRealFunctionUP
  RealClassOneSegmentIntegral RealSubsetIntegralGraph TotalScalarCutoff
  RealDominatedIntegralLimit RealErrorOrderLimit ExtendedRealOrderLimit GeometricUniformTail
  RealExponentialUP RealExponentialSealed RealExponentialLaws FlatExponentialPowerBound
  CircularTrigonometrySealed BorelFunctionBasic SobolevTaylorMeasurability.
From Grafakos2014 Require Import GaussianNormalization GaussianContourBounds.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HorizontalDerivativeIntegral.
Variable R : realType.
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation M := (real_line_metric R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation exp := (@RealExponential.exponential R).
Local Notation hExp := (@RealExponential.laws R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation E := (@grafakos_gaussian_contour_envelope R).
Local Notation K := (@grafakos_gaussian_contour_derivative_envelope R).
Local Notation Int f a := (is_measure_integral L (real_total_integrand f) a%:E).

Lemma grafakos_scalar_continuous_class_zero (f : M -> M) :
  continuous f -> norm_class_zero NS NS setT f.
Proof.
move=> hf t _; split; first exact: norm_full_domain_interior.
move=> e he.
have hBall : nbhs (f t) [set y : M | `|f t-y| < e].
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP (f t) _)).
  exists e=> //.
have [r hr hR] := (proj1 (metricType_numDomainType.nbhs_mdistP (t : M) _)) (hf t _ hBall).
exists r; split=> // x _ hx.
have hTime : mdist (t : M) ((t+x) : M) < r.
  by rewrite real_line_metric_distanceE opprD addrA subrr add0r normrN.
have hVal := hR _ hTime.
change (is_true (`|f t-f (t+x)| < e)) in hVal.
by rewrite -opprB normrN.
Qed.

Theorem grafakos_2_2_9_horizontal_derivative_integral (u du : M -> M) B :
  continuous du ->
  (forall t, has_norm_differential NS NS setT u t
    (@scalar_coefficient_linear_map R R^o (du t))) ->
  (forall t, `|u t| <= E B t) -> (forall t, `|du t| <= K B t) ->
  Int du 0.
Proof.
move=> hdu hDiff hU hD.
pose I n := [set t : R | t \in `[-(n%:R : R), n%:R]].
pose w n := total_scalar_cutoff (I n) du.
pose z n := u (n%:R : R)-u (-(n%:R : R)).
have hFTC n : Int (w n) (z n).
  have hn0 : -(n%:R:R) <= 0 by rewrite oppr_le0 ler0n.
  have hn := le_trans hn0 (@ler0n R n).
  have hi := @real_class_one_segment_integral R u du _ _ hn hDiff
    (@grafakos_scalar_continuous_class_zero du hdu).
  have hOn t : I n t -> w n t = du t by move=> ht; rewrite /w total_scalar_cutoff_on.
  have hOff t : ~ I n t -> w n t = 0 by move=> ht; rewrite /w total_scalar_cutoff_off.
  exact: (@real_subset_integral_total R R L (I n) du (w n) _ hOn hOff).1 hi.
have hDMeas := @sobolev_borel_scalar_integrand_measurable R M L hL
  (@lebesgue_scalar_borel_measurable R) du (continuous_borel_function hdu).
have hAbs n t : `|w n t| <= K B t.
  case: (pselect (I n t))=> ht.
  - by rewrite /w total_scalar_cutoff_on.
  rewrite /w total_scalar_cutoff_off // normr0.
  exact: le_trans (normr_ge0 _) (hD t).
have hLimit t : extended_order_limit (fun n => (w n t)%:E) (du t)%:E.
  apply: real_error_extended_order_limit=> e he.
  exists (Num.bound `|t|)=> n hn.
  have hUp : `|t| <= (n%:R:R).
    apply: le_trans (ltW (archi_boundP (normr_ge0 t))) _.
    by rewrite ler_nat.
  have hIn : I n t.
    rewrite /I /mkset in_itv.
    change (-(n%:R:R) <= t <= n%:R).
    by move: hUp; rewrite ler_norml.
  by rewrite /w total_scalar_cutoff_on // subrr normr0.
pose q := exp (-pi).
have hp := @grafakos_gaussian_half_period_positive R.
have hq : 0 < q < 1.
  rewrite /q (real_exponential_positive hExp) -{1}(real_exponential_zero hExp).
  by rewrite (real_exponential_strict_order hExp) oppr_lt0.
have hDecay n : exp (-pi*(n%:R:R)^+2) <= q^+n.
  rewrite /q -(real_exponential_natural_multiple n (-pi)).
  have hN : (n%:R:R) <= (n%:R:R)^+2.
    case: n=> [|n]; first by rewrite expr0n.
    have h1 : (1:R) <= n.+1%:R by rewrite ler1n.
    have hpN : (0:R) < n.+1%:R by rewrite ltr0n.
    by rewrite expr2 -{1}(mul1r (n.+1%:R:R)) (ler_pM2r hpN).
  have e : (n%:R:R)*(-pi) = - (pi*n%:R) by ring.
  rewrite e mulNr real_exponential_order lerN2.
  exact: (@ler_wpM2l R pi (ltW hp) _ _ hN).
have hz : extended_order_limit (fun n => (z n)%:E) 0.
  apply: real_error_extended_order_limit=> eps he.
  pose A := (2*exp (pi*B^+2)).
  have hA : 0 <= A := mulr_ge0 (@ler0n R 2) (ltW (real_exponential_positive hExp _)).
  have [N hN] := @geometric_uniform_tail R q A eps hq hA he.
  exists N=> n hn.
  rewrite subr0 /z.
  apply: le_lt_trans _ (hN n hn).
  have hSum := lerD (hU (n%:R:R)) (hU (-(n%:R:R))).
  have eN : (-(n%:R:R))^+2 = (n%:R:R)^+2 by rewrite !expr2 mulNr mulrN opprK.
  rewrite /grafakos_gaussian_contour_envelope eN -mulrDl in hSum.
  have h0 := ler_normD (u (n%:R:R)) (-u (-(n%:R:R))).
  rewrite normrN in h0.
  apply: le_trans h0 _.
  apply: le_trans hSum _.
  have e : exp (pi*B^+2)+exp (pi*B^+2) = A by rewrite /A; ring.
  rewrite e mulrC.
  exact: (@ler_wpM2r R A hA _ _ (hDecay n)).
have hK : is_measure_summable L (real_total_integrand (K B)).
  exists (2*pi*exp (pi*B^+2)*(pi^-1+B)).
  exact: (@grafakos_gaussian_contour_derivative_envelope_integral R B).
exact (@real_dominated_integral_limit R R L hL w du (K B) z 0 hK hDMeas hAbs hLimit hFTC hz).
Qed.
End HorizontalDerivativeIntegral.
