(** OpenAI (2026), Lemma 7.1. Decay of the Fourier coefficients of a cut-off *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology set_interval normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed ComplexScalarCoordinateBounds.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import ContactAction ContactInterval ContactPrimitive
  FitPhase FitCurve FitContinuous FitIntegral.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports.

Section FitIntegrateParts.
Variable R : realType.
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation K := (@CircularTrigonometry.cosine R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation c := (@aer_fit_complex R).
Local Notation P := (@aer_fit_phase R).
Local Notation ct := (@aer_fit_continuous R).
Local Notation dc := (@aer_fit_derivative R).
Local Notation sc f := (continuous (f : line -> line)).
Variables a b : R.
Local Notation I := (@aer_contact_integral R a b).
Local Notation J := (@aer_fit_integral R a b).
Local Notation mode f k := (fun t => f t*P (k*t)).
Hypotheses (ap : 0 < a) (ab : a <= b).


(** Source for [aer_fit_mode_bound]: blueprint eq:ce:inverse.
    The exponential does not increase the modulus. *)
Lemma aer_fit_mode_bound f k M :
  ct f -> 0 <= M -> (forall x, a <= x <= b -> N (f x) <= M) ->
  N (J (mode f k)) <= 2*((b-a)*M).
Proof.
move=> cf mp bd.
have cont := aer_fit_continuous_product cf (@aer_fit_phase_continuous R k).
apply: (aer_fit_integral_bound ab cont mp)=> t hit.
by rewrite complex_modulus_mul aer_fit_phase_modulus mulr1; exact (bd t hit).
Qed.

(** Source for [aer_fit_integration_by_parts]: blueprint
    eq:ce:inverse. Integrate the derivative of the product
    of the cut-off and the exponential. Both endpoint terms vanish. *)
Theorem aer_fit_integration_by_parts f g k :
  ct f -> ct g -> f a = 0 -> f b = 0 ->
  (forall t, a <= t <= b -> dc f t (g t)) ->
  J (mode g k) = -(emb k*ii*J (mode f k)).
Proof.
move=> cf cg fa fb der.
pose z := emb k*ii.
pose u := mode f k.
pose v := mode g k.
have cu : ct u := aer_fit_continuous_product cf (@aer_fit_phase_continuous R k).
have cv : ct v := aer_fit_continuous_product cg (@aer_fit_phase_continuous R k).
have cz := aer_fit_continuous_product (@aer_fit_continuous_constant R z) cu.
have whole := aer_fit_continuous_add cv cz.
have full t (hit : a <= t <= b) : dc u t (v t+z*u t).
  have eqn : z*u t = f t*(emb k*(ii*P (k*t))) by rewrite /z /u; ring.
  rewrite eqn.
  exact (aer_fit_product_derivative (der t hit) (@aer_fit_phase_derivative R k t)).
have zero := @aer_fit_integral_primitive R a b ab _ u ap whole full.
rewrite (aer_fit_integral_add ab cv cz) (aer_fit_integral_scale ab z cu) in zero.
have ua : u a = 0 by rewrite /u fa mul0r.
have ub : u b = 0 by rewrite /u fb mul0r.
rewrite ua ub subrr in zero.
rewrite addrC in zero.
exact (esym (addr0_eq zero)).
Qed.

(** Source for [aer_fit_integration_decay]: blueprint
    eq:ce:inverse. Repeat integration by parts on the prescribed
    finite ladder of derivatives. *)
Theorem aer_fit_integration_decay (u : nat -> R -> C) d k M :
  (forall j, (j <= d)%N -> ct (u j)) ->
  (forall j, (j < d)%N -> u j a = 0 /\ u j b = 0) ->
  (forall j, (j < d)%N -> forall t, a <= t <= b -> dc (u j) t (u j.+1 t)) ->
  0 <= M -> (forall x, a <= x <= b -> N (u d x) <= M) ->
  `|k|^+d*N (J (mode (u 0%N) k)) <= 2*((b-a)*M).
Proof.
move=> cont off der mp bd.
have same j (jd : (j <= d)%N) : `|k|^+j*N (J (mode (u 0%N) k)) =
    N (J (mode (u j) k)).
  elim: j jd=> [|j ih] jd; first by rewrite expr0 mul1r.
  have prev := leq_trans (leqnSn j) jd.
  have [fa fb] := off j jd.
  have eqn := aer_fit_integration_by_parts k (cont j prev) (cont j.+1 jd)
    fa fb (der j jd).
  rewrite exprS -mulrA (ih prev) eqn.
  by rewrite (real_seminorm_negate (@complex_modulus_real_norm R).1)
    !complex_modulus_mul complex_modulus_real aer_fit_imaginary_modulus mulr1.
rewrite (same d (leqnn _)).
exact (aer_fit_mode_bound k (cont d (leqnn _)) mp bd).
Qed.

(** Source for [aer_fit_fractional_frequency]: blueprint
    eq:ce:inverse. After dilation, separate the integral part of
    the frequency. The remaining shift has absolute value at
    most one and is harmless at any fixed derivative order. *)
Lemma aer_fit_fractional_frequency (n : int) (x M y : R) d :
  `|x| <= 1 -> 0 <= y -> y <= M -> `|x-n%:~R|^+d*y <= M ->
  (1+ `|n%:~R:R|)^+d*y <= 3^+d*M.
Proof.
move=> small yp low high.
have tri := ler_normD x (n%:~R-x).
rewrite addrC subrK distrC in tri.
have pos : 0 <= 1+ `|n%:~R:R| by rewrite addr_ge0 ?normr_ge0 ?ler01.
have three : 0 <= (3:R)^+d by rewrite exprn_ge0 ?ler0n.
case: (lerP `|x-n%:~R| 1)=> bound.
- have le : 1+ `|n%:~R:R| <= 3 by lra.
  exact (le_trans (ler_wpM2r yp (lerXn2r d pos (ler0n R 3) le))
    (ler_wpM2l three low)).
have le : 1+ `|n%:~R:R| <= 3* `|x-n%:~R| by lra.
have power := lerXn2r d pos (le_trans pos le) le.
rewrite exprMn in power.
by apply: le_trans (ler_wpM2r yp power) _; rewrite -mulrA; exact (ler_wpM2l three high).
Qed.
End FitIntegrateParts.
