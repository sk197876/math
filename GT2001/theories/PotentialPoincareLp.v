(** Gilbarg and Trudinger (2001), (7.37), p. 161.
    Apply the order-one potential estimate at p > 1 to (7.36). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom EuclideanInnerProduct InnerNorm InnerMetric
  EuclideanLebesgueDimensions EuclideanBallVolume RealPower RealPowerContinuity
  RealPowerSuccessor RealPowerNaturalHausdorff ConjugateExponents RealNormUP NormMetric
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  SummableRealArithmetic ProductMeasure RestrictedIntegralIdentity TotalScalarLpUP.
From GT2001 Require Import PotentialTranslation PotentialLpIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialPoincareLp.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Local Notation B := (n%:R * omega).
Variables (U : set T) (v p : R).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation K x y := (real_power (N (x-y)) (1-n%:R)).
Local Notation rho := (real_power (v/omega) (n%:R)^-1).
Local Notation q := (finite_conjugate_exponent p).
Local Notation pow s := (real_power `|s| p).
Local Notation Meas f := (@is_measure_measurable_function R T
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)] mu
  (total_scalar_function f)).
Variables (f u : T -> R) (Du : T -> Hom T R^o).
Local Notation G x y := (Du y (x-y) / (N (y-x))^+n).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem gt_7_37_smooth_lp_poincare (a : R) :
  (0 < n)%N -> 0 < v -> 1 < p -> measure_measurable Leb U -> Leb U = v%:E ->
  (forall y, 0 <= f y) -> (forall y w, `|Du y w| <= f y * N w) ->
  (forall y, ~ U y -> Du y = 0) ->
  (forall x, U x -> is_measure_integral Leb
    (real_total_integrand (fun z : T => Du (x+z) (-z) / (N z)^+n)) (B*u x)%:E) ->
  Int (fun y : T => pow (f y)) a ->
  is_measure_measurable_function (product_measure hm hm)
    (real_total_integrand (fun s : T*T => pow (f s.2) * K s.1 s.2)) ->
  is_measure_measurable_function mu (real_total_integrand (fun x : T => pow (B*u x))) ->
  (forall x, U x -> Meas (fun y : T => real_power (K x y) q^-1)) ->
  (forall x, U x -> Meas (fun y : T => real_power (K x y) p^-1 * f y)) ->
  exists b : R, Int (fun x : T => pow (u x)) b /\ 0 <= b <= real_power rho p*a.
Proof.
move=> hn hv hp hU hVol hf hDu hOff hFormula hF hJoint hU2 hRoot hWeighted.
have hB : 0 < B by rewrite mulr_gt0 ?ltr0n //; exact: (euclidean_unit_ball_volumeE R n).2.
have hRep x : U x -> Int (fun y : T => G x y) (B*u x).
  move=> hx.
  have h := @gt_7_14_translate_potential_formula R n U Du x (B*u x) hOff (@hFormula x hx).
  exact: ((@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hU).2 h).
have hKernel x y : `|G x y| <= K x y * f y.
  case: (eqVneq x y)=> [->|hxy].
  - rewrite subrr linear0 mul0r normr0.
    exact: mulr_ge0 (real_power_nonnegative _ _) (hf y).
  have hr : 0 < N (x-y) by rewrite inner_norm_gt0 subr_eq0.
  have hInv : 0 <= ((N (x-y))^+n)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
  have hNorm : N (y-x) = N (x-y) by rewrite -opprB inner_normN.
  rewrite hNorm normrM (ger0_norm hInv).
  apply: le_trans (@ler_wpM2r R _ hInv _ _ (hDu y (x-y))) _.
  have he : K x y = N (x-y) * ((N (x-y))^+n)^-1.
    rewrite (@real_power_add_exponents_positive R (N (x-y)) 1 (-n%:R) hr).
    by rewrite real_power_one_exponent ?ltW // real_power_negative_exponent ?ltW //
      real_power_natural_exponent ?ltW.
  by rewrite he -mulrA mulrC.
have [b [hInt /andP [hb0 hb]]] := @gt_7_12_order_one_lp_bound R n U v p f
  (fun x => B*u x) (fun x y => G x y) a hn hv hp hU hVol hF hJoint hU2 hKernel hRep hRoot hWeighted.
pose s := real_power B p.
have hs : 0 < s := real_power_strictly_positive _ hB.
have hN : s^-1 * s = 1 by rewrite mulVf ?gt_eqF.
have hEq : (fun x : T => s^-1 * pow (B*u x)) = (fun x => pow (u x)).
  apply: funext=> x.
  rewrite normrM (ger0_norm (ltW hB)) real_power_product ?normr_ge0 ?ltW // -/s.
  by rewrite mulrA hN mul1r.
have hScaled := @real_total_integral_scale R T mu hm _ b s^-1 hInt.
exists (s^-1*b); split; first by rewrite -hEq.
have hInv : 0 <= s^-1 by rewrite invr_ge0 ltW.
apply/andP; split; first exact: mulr_ge0 hInv hb0.
apply: le_trans (@ler_wpM2l R s^-1 hInv _ _ hb) _.
have he : real_power (B*rho) p = s*real_power rho p.
  by rewrite real_power_product ?real_power_nonnegative ?ltW.
rewrite he (mulrA s^-1 (s * real_power rho p) a).
by rewrite (mulrA s^-1 s (real_power rho p)) hN mul1r.
Qed.
End PotentialPoincareLp.
