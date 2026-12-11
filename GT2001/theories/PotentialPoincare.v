(** Gilbarg and Trudinger (2001), (7.36)–(7.37), pp. 161–162.
    The smooth Poincaré estimate at exponent two from the signed
    potential representation and the order-one kernel bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric RealNormUP NormMetric EuclideanLebesgueDimensions
  EuclideanBallVolume RealPower RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  ProductMeasure TotalScalarLpUP.
From GT2001 Require Import PotentialTranslation PotentialLtwoIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmoothPoincare.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation N := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation omega := (@euclidean_unit_ball_volume R n).
Local Notation B := (n%:R * omega).
Variables (U : set T) (v : R).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation K x y := (real_power (N (x-y)) (1-n%:R)).
Local Notation rho := (real_power (v/omega) (n%:R)^-1).
Local Notation Meas f := (@is_measure_measurable_function R T
  [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)] mu (total_scalar_function f)).
Variables (f u : T -> R) (Du : X -> Hom X R^o).
Local Notation G x y := (Du y (x-y) / (N (y-x))^+n).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem gt_7_37_smooth_ltwo_poincare (a : R) :
  (0 < n)%N -> 0 < v -> measure_measurable Leb U -> Leb U = v%:E ->
  (forall y, 0 <= f y) -> (forall y w, `|Du y w| <= f y * N w) ->
  (forall y, ~ U y -> Du y = 0) ->
  (forall x, U x -> is_measure_integral Leb
    (real_total_integrand (fun z : T => Du (x+z) (-z) / (N z)^+n)) (B*u x)%:E) ->
  Int (fun y : T => (f y)^+2) a ->
  is_measure_measurable_function (product_measure hm hm)
    (real_total_integrand (fun p : T*T => (f p.2)^+2 * K p.1 p.2)) ->
  is_measure_measurable_function mu (real_total_integrand (fun x : T => (B*u x)^+2)) ->
  (forall x, U x -> Meas (fun y : T => Num.sqrt (K x y))) ->
  (forall x, U x -> Meas (fun y : T => Num.sqrt (K x y) * f y)) ->
  exists b : R, Int (fun x : T => (u x)^+2) b /\ 0 <= b <= rho^+2*a.
Proof.
move=> hn hv hU hVol hf hDu hOff hFormula hF hJoint hU2 hRoot hWeighted.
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
have [b [hInt /andP [hb0 hb]]] := @gt_7_12_order_one_ltwo_bound R n U v f
  (fun x => B*u x) (fun x y => G x y) a hn hv hU hVol hF hJoint hU2 hKernel hRep hRoot hWeighted.
have hB0 : B != 0 := lt0r_neq0 hB.
have hN : (B^+2)^-1 * B^+2 = 1 by rewrite mulVf ?expf_eq0.
have hEq : (fun x : T => (B^+2)^-1 * (B*u x)^+2) = (fun x : T => (u x)^+2).
  apply: funext=> x.
  have he : (B*u x)^+2 = B^+2*(u x)^+2 by exact: exprMn.
  rewrite he.
  by rewrite (mulrA (B^+2)^-1 (B^+2) ((u x)^+2)) hN mul1r.
have hScaled := @real_total_integral_scale R T mu hm _ b (B^+2)^-1 hInt.
exists ((B^+2)^-1*b); split; first by rewrite -hEq.
have hInv : 0 <= (B^+2)^-1 by rewrite invr_ge0 sqr_ge0.
apply/andP; split; first exact: mulr_ge0 hInv hb0.
apply: le_trans (@ler_wpM2l R (B^+2)^-1 hInv _ _ hb) _.
have he : (B*rho)^+2 = B^+2*rho^+2 by exact: exprMn.
rewrite he (mulrA (B^+2)^-1 ((B^+2)*(rho^+2)) a).
by rewrite (mulrA (B^+2)^-1 (B^+2) (rho^+2)) hN mul1r.
Qed.
End SmoothPoincare.
