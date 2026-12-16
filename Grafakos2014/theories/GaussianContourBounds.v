(** Grafakos (2014), Example 2.2.9, pp. 108–109.
    The contour functions and their first derivatives have
    integrable Gaussian majorants uniform on bounded sets of shifts. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import RealExponentialUP RealExponentialLaws RealExponentialSealed
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP
  LebesgueScalarMeasure MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic.
From Grafakos2014 Require Import GaussianNormalization GaussianContourDifferential.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContourBounds.
Variable R : realType.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation cos := (@CircularTrigonometry.cosine R).
Local Notation sin := (@CircularTrigonometry.sine R).
Local Notation hExp := (@RealExponential.laws R).
Local Notation hTrig := (circular_trig_basic (@CircularTrigonometry.laws R)).
Local Notation L := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation Int f a := (is_measure_integral L (real_total_integrand f) a%:E).

Definition grafakos_gaussian_contour_envelope (B t : R) :=
  exp (pi*B^+2)*exp (-pi*t^+2).
Definition grafakos_gaussian_contour_derivative_envelope (B t : R) :=
  2*pi*exp (pi*B^+2)*(`|t|*exp (-pi*t^+2)+B*exp (-pi*t^+2)).

Lemma grafakos_gaussian_contour_envelope_integral B :
  Int (grafakos_gaussian_contour_envelope B) (exp (pi*B^+2)).
Proof.
have h := @real_total_integral_scale R R L hL _ 1 (exp (pi*B^+2))
  (@grafakos_2_2_9_unit_gaussian_integral R).
by rewrite mulr1 in h.
Qed.

Lemma grafakos_gaussian_contour_derivative_envelope_integral B :
  Int (grafakos_gaussian_contour_derivative_envelope B)
    (2*pi*exp (pi*B^+2)*(pi^-1+B)).
Proof.
have h0 := @real_total_integral_scale R R L hL _ 1 B
  (@grafakos_2_2_9_unit_gaussian_integral R).
rewrite mulr1 in h0.
have h := @real_total_integral_add R R L hL _ _ _ _ (@grafakos_gaussian_first_moment R) h0.
exact: (@real_total_integral_scale R R L hL _ _ (2*pi*exp (pi*B^+2)) h).
Qed.

Local Lemma contour_exponential_bound B t s :
  `|s| <= B -> exp (pi*(s^+2-t^+2)) <= grafakos_gaussian_contour_envelope B t.
Proof.
move=> hs.
have hp := ltW (@grafakos_gaussian_half_period_positive R).
have hB := le_trans (normr_ge0 s) hs.
have hs2 : s^+2 <= B^+2.
  have he : s^+2 = `|s|^+2 by rewrite -normrX ger0_norm ?sqr_ge0.
  by rewrite he (ler_sqr (normr_ge0 s) hB).
have e : pi*(s^+2-t^+2) = pi*s^+2+(-pi)*t^+2 by ring.
rewrite e (real_exponential_add hExp) /grafakos_gaussian_contour_envelope.
apply: (@ler_wpM2r R _ (ltW (real_exponential_positive hExp _))).
rewrite real_exponential_order.
exact: (@ler_wpM2l R pi hp _ _ hs2).
Qed.

Theorem grafakos_2_2_9_gaussian_contour_bounds B t s :
  `|s| <= B ->
  `|grafakos_gaussian_contour_real t s| <= grafakos_gaussian_contour_envelope B t /\
  `|grafakos_gaussian_contour_imaginary t s| <= grafakos_gaussian_contour_envelope B t.
Proof.
move=> hB.
have hE := contour_exponential_bound t hB.
have hi := ltW (real_exponential_positive hExp (pi*(s^+2-t^+2))).
have hc := @ler_wpM2l R _ hi _ _ (real_cosine_bound hTrig (2*pi*t*s)).
have hs := @ler_wpM2l R _ hi _ _ (real_sine_bound hTrig (2*pi*t*s)).
rewrite mulr1 in hc hs.
rewrite /grafakos_gaussian_contour_real /grafakos_gaussian_contour_imaginary
  !normrM normrN !(ger0_norm hi).
exact: conj (le_trans hc hE) (le_trans hs hE).
Qed.

Local Lemma contour_linear_bound (a b u v : R) :
  `|u| <= 1 -> `|v| <= 1 -> `|a*u-b*v| <= `|a|+`|b|.
Proof.
move=> hu hv.
apply: le_trans (ler_normD _ _) _.
rewrite normrN !normrM.
have ha := @ler_wpM2l R _ (normr_ge0 a) _ _ hu.
have hb := @ler_wpM2l R _ (normr_ge0 b) _ _ hv.
rewrite mulr1 in ha.
rewrite mulr1 in hb.
exact: lerD ha hb.
Qed.

Theorem grafakos_2_2_9_gaussian_contour_derivative_bounds B t s :
  `|s| <= B ->
  `|grafakos_gaussian_contour_real_dt t s| <= grafakos_gaussian_contour_derivative_envelope B t /\
  `|grafakos_gaussian_contour_imaginary_dt t s| <= grafakos_gaussian_contour_derivative_envelope B t.
Proof.
move=> hB.
pose c := cos (2*pi*t*s); pose d := sin (2*pi*t*s).
pose K := (2*pi).
pose E := exp (pi*(s^+2-t^+2)).
have hE0 : 0 <= E := ltW (real_exponential_positive hExp _).
have hK0 : 0 <= K := mulr_ge0 (@ler0n R 2) (ltW (@grafakos_gaussian_half_period_positive R)).
have hCos : `|c| <= 1 := real_cosine_bound hTrig _.
have hSin : `|d| <= 1 := real_sine_bound hTrig _.
have hBnd z : `|z| <= `|t|+`|s| ->
    `|E*(K*z)| <= grafakos_gaussian_contour_derivative_envelope B t.
  move=> hz.
  rewrite (normrM E (K*z)) (normrM K z) (ger0_norm hE0) (ger0_norm hK0).
  have hZ := le_trans hz (lerD (lexx `|t|) hB).
  have hz0 := mulr_ge0 hK0 (normr_ge0 z).
  have hkz := @ler_wpM2l R K hK0 _ _ hZ.
  have h := ler_pM hE0 hz0 (contour_exponential_bound t hB) hkz.
  have e : grafakos_gaussian_contour_envelope B t*(K*(`|t|+B)) =
      grafakos_gaussian_contour_derivative_envelope B t.
    by rewrite /grafakos_gaussian_contour_envelope /grafakos_gaussian_contour_derivative_envelope /K; ring.
  by rewrite e in h.
change (`|E*(-2*pi*t*c-2*pi*s*d)| <= grafakos_gaussian_contour_derivative_envelope B t /\
  `|E*(2*pi*t*d-2*pi*s*c)| <= grafakos_gaussian_contour_derivative_envelope B t).
have eR : -2*pi*t*c-2*pi*s*d = K*((-t)*c-s*d) by rewrite /K; ring.
have eI : 2*pi*t*d-2*pi*s*c = K*(t*d-s*c) by rewrite /K; ring.
rewrite eR eI; split; apply: hBnd.
- by move: (@contour_linear_bound (-t) s c d hCos hSin); rewrite normrN.
exact: (@contour_linear_bound t s d c hSin hCos).
Qed.
End ContourBounds.
