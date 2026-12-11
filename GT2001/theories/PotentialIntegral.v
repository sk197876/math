(** Gilbarg and Trudinger (2001), Lemma 7.14 and (7.36).
    Integrability of the signed potential of a smooth compact test,
    using the order-one kernel in (7.32). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureSubsetIntegral MeasureIntegralUP MeasurableFunctionUP
  RealPower RealPowerContinuity RealPowerSuccessor RealPowerNaturalHausdorff RealSubsetIntegralGraph TotalScalarCutoff
  SummableRealFunctionUP SummableRealArithmetic VectorDaniellPairingMeasurability.
From GT2001 Require Import PotentialKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OrderOnePotential.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).

(** The formula in the proof of 7.14 is absolutely integrable if
    the translated derivative is supported in the ball of radius L.
    The value of the integrand at its centre is zero. *)
Theorem gt_7_14_potential_integrable (Du : X -> Hom X R^o) (x : X) (L M : R) :
  (0 < n)%N -> 0 < L -> 0 <= M ->
  (forall z v, N z <= L -> `|Du (x+z) v| <= M * N v) ->
  (forall z, L < N z -> Du (x+z) = 0) ->
  let g (z : T) := Du (x+z) (-z) / (N z)^+n in
  is_measure_measurable_function Leb (real_total_integrand g) ->
  exists a : R, is_measure_integral Leb (real_total_integrand g) a%:E /\
    `|a| <= M * (n%:R * euclidean_unit_ball_volume R n) * L.
Proof.
move=> hn hL hM hDu hOff g hMeas.
pose B := [set z : T | 0 < N z <= L].
pose d (z : T) := real_power (N z) (1-n%:R).
pose w := total_scalar_cutoff B d.
have h0 : 0 < (1:R) := ltr01.
have hI := @gt_7_32_ball_kernel_integral R n 1 L hn h0 hL.
rewrite invr1 mul1r real_power_one_exponent ?ltW // in hI.
have hW := (@real_subset_integral_total R T Leb B d w _
  (@total_scalar_cutoff_on R T B d) (@total_scalar_cutoff_off R T B d)).1 hI.
have hm := @euclidean_lebesgue_is_measure R n.
have hInt := @real_total_integral_scale R T Leb hm w _ M hW.
have hB z : `|g z| <= M * w z.
  case: (pselect (B z))=> hx.
    have /andP [hp hr] : 0 < N z <= L := hx.
    have h := hDu z (-z) hr.
    rewrite inner_normN in h.
    have hInv : 0 <= ((N z)^+n)^-1 by rewrite invr_ge0 exprn_ge0 // ltW.
    rewrite /g normrM (ger0_norm hInv) /w total_scalar_cutoff_on //.
    apply: le_trans (@ler_wpM2r R ((N z)^+n)^-1 hInv _ _ h) _.
    have e : d z = N z * ((N z)^+n)^-1.
      rewrite /d (@real_power_add_exponents_positive R (N z) 1 (-n%:R) hp).
      rewrite (@real_power_one_exponent R (N z) (ltW hp)).
      rewrite (@real_power_negative_exponent R (N z) n%:R hp).
      by rewrite (@real_power_natural_exponent R (N z) n (ltW hp)).
    by rewrite e mulrA.
  rewrite /w total_scalar_cutoff_off // mulr0.
  case: (eqVneq z 0)=> [->|hz].
    by rewrite /g oppr0 linear0 mul0r normr0.
  have hp : 0 < N z by rewrite inner_norm_gt0.
  have hLz : L < N z.
    by rewrite ltNge; apply/negP=> hl; apply: hx; apply/andP; split.
  by rewrite /g hOff // mul0r normr0.
have [a [ha hb]] := real_total_dominated_integral hm hMeas hInt hB.
exists a; split=> //.
by rewrite -mulrA.
Qed.
End OrderOnePotential.
