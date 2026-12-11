(** Federer (1969), 5.2.4, p. 538, the last one-dimensional integral
    in the estimate for the highest derivative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology ring.
From Federer Require Import ExtendedRealOrderTopology RealPower RealPowerRadialIntegral RealPowerHalfNatural
  RealPowerContinuity RealPowerSuccessor RealPowerNaturalHausdorff
  RealMetricBackground LebesgueScalarMeasure ScalarAffinePushforward
  MeasureUP MeasurePushforward MeasureScaleIntegral MeasureIntegralUP
  MeasureSubsetIntegral MeasureIntegralGraphEquivalence
  InjectivePushforwardIntegral SummableRealFunctionUP PartialFunctionUP PartialZeroExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [sobolev_taylor_weight_integral]: the final line of
    the Taylor remainder estimate in Federer 5.2.4, p. 538.
    For every positive p the integral of (1-t)^(p-1) over
    0 <= t < 1 is 1/p. Taking p = N-m/2 gives the required
    factor. The existing positive radial integral covers the
    possibly unbounded integrand at the right endpoint. *)
Lemma sobolev_taylor_weight_integral (R : realType) (p : R) :
  0 < p ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) [set t : R | 0 <= t < 1]
    (real_total_integrand (fun t => real_power (1-t) (p-1))) (p^-1)%:E.
Proof.
move=> hp.
pose L := @lebesgue_scalar_measure R.
pose F (t : R) := 1-t.
have hInj : injective F by move=> s t; exact: subrI.
have hPush : measure_pushforward F L = L.
  have hNe : (-1 : R) != 0 by rewrite oppr_eq0 oner_eq0.
  have hAff := @scalar_affine_pushforward_measure R (-1) 1 hNe.
  have hF : (fun t : R => -1*t+1) = F.
    by apply: funext=> t; rewrite mulN1r addrC.
  rewrite hF normrN normr1 invr1 in hAff.
  rewrite hAff.
  by apply: funext=> A; rewrite /measure_scale mul1e.
have hOne : (0 < (1 : R)) := ltr01.
have hi := @positive_radius_power_integral R p 1 hp hOne.
rewrite real_power_one_base mulr1 in hi.
rewrite -/L -hPush in hi.
have ht := (@injective_pushforward_integral_iff R R R L
  (lebesgue_scalar_is_measure R) F (real_total_integrand (positive_radius_power p 1))
  hInj (p^-1)%:E).2 hi.
apply: (@measure_integral_graph_equivalent R R L _ _ _ _ ht)=> t z.
change (partial_function_graph (real_total_integrand (positive_radius_power p 1)) (F t) z <->
  partial_function_graph (partial_function_zero_extension
    (0%E : extended_real_line R) [set t : R | 0 <= t < 1]
    (real_total_integrand (fun t => real_power (1-t) (p-1)))) t z).
have hTest : (0 < F t <= 1) = (0 <= t < 1).
  by rewrite /F subr_gt0 lerBlDr addrC lerDr andbC.
case h : (0 <= t < 1).
- have hon : ([set u : R | 0 <= u < 1]) t by rewrite /= h.
  rewrite (partial_function_zero_extension_on _ _ _ hon) !real_total_integrand_graph.
  by rewrite /positive_radius_power hTest h.
- have hn : ~ ([set u : R | 0 <= u < 1]) t by rewrite /= h.
  rewrite (partial_function_zero_extension_off _ _ _ hn) real_total_integrand_graph.
  by rewrite /positive_radius_power hTest h.
Qed.

(** Source for [sobolev_taylor_scaled_weight]: second and third integral
    bounds for the remainder in Federer 5.2.4, p. 538. The inverse square
    root of the volume factor changes the exponent of the Taylor weight
    from N-1 to N-1-m/2. *)
Lemma sobolev_taylor_scaled_weight (R : realType) m k (s : R) :
  0 < s ->
  s^+k * (Num.sqrt (s^+m))^-1 = real_power s (k%:R-m%:R/2).
Proof.
move=> hs.
have hRoot : Num.sqrt (s^+m) = (Num.sqrt s)^+m.
  have hSq : ((Num.sqrt s)^+m)^+2 = s^+m by rewrite exprAC sqr_sqrtr ?ltW.
  by rewrite -{1}hSq sqrtr_sqr ger0_norm ?exprn_ge0 ?sqrtr_ge0.
rewrite hRoot -real_power_half_natural // -real_power_negative_exponent //
  -(@real_power_natural_exponent R s k (ltW hs))
  -real_power_add_exponents_positive //.
Qed.
