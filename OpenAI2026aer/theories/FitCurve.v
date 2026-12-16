(** OpenAI (2026), Lemma 7.1. Differentiation of complex Fourier kernels *)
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
From OpenAI2026aer Require Import ContactRegularDerivative FitPhase.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports.

Section FitCurve.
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


(** Source for [aer_fit_continuous]: blueprint eq:ce:inverse.
    Keep the real and imaginary parts as scalar curves. *)
Definition aer_fit_continuous (f : R -> C) :=
  continuous (fun t : line => (re (f t) : line)) /\
  continuous (fun t : line => (im (f t) : line)).
Local Notation ct := aer_fit_continuous.

(** Source for [aer_fit_derivative]: blueprint eq:ce:inverse.
    Differentiate each coordinate with respect to the same
    real parameter. *)
Definition aer_fit_derivative (f : R -> C) (x : R) (z : C) :=
  D (fun t => re (f t)) x (re z) /\ D (fun t => im (f t)) x (im z).
Local Notation dc := aer_fit_derivative.

(** Source for [aer_fit_derivative_continuous]: blueprint
    eq:ce:inverse. Differentiability implies continuity in each
    coordinate. *)
Lemma aer_fit_derivative_continuous f :
  (forall x, exists z, dc f x z) -> ct f.
Proof.
move=> diff; split=> x; have [z [dr di]] := diff x.
- exact (real_derivative_continuous_at dr).
exact (real_derivative_continuous_at di).
Qed.

(** Source for [aer_fit_embedded_derivative]: blueprint
    eq:ce:inverse. A real cut-off has zero imaginary part. *)
Lemma aer_fit_embedded_derivative f x y :
  D f x y -> dc (fun t => emb (f t)) x (emb y).
Proof.
move=> df; split.
- have same : (fun t => re (emb (f t))) = f by apply: funext=> t; rewrite re_embed.
  by rewrite same re_embed.
have same : (fun t => im (emb (f t))) = (fun _ => 0) by apply: funext=> t; rewrite im_embed.
rewrite same im_embed.
have z := @scalar_slope_actual_derivative R 0 x.
have eqn : (fun t : R => 0*t) = (fun _ => 0) by apply: funext=> t; rewrite mul0r.
by rewrite eqn in z.
Qed.

(** Source for [aer_fit_scaled_derivative]: blueprint
    eq:ce:inverse. Multiplication by a fixed scalar commutes
    with differentiation. *)
Lemma aer_fit_scaled_derivative z f x y :
  dc f x y -> dc (fun t => z*f t) x (z*y).
Proof.
move=> [dr di]; split.
- have same : (fun t => re (z*f t)) = (fun t => re z*re (f t)-im z*im (f t))
    by apply: funext=> t; rewrite re_mul.
  rewrite same re_mul.
  exact (has_real_curve_derivative_subtract (real_curve_derivative_scale _ dr)
    (real_curve_derivative_scale _ di)).
have same : (fun t => im (z*f t)) = (fun t => re z*im (f t)+im z*re (f t))
  by apply: funext=> t; rewrite im_mul.
rewrite same im_mul.
exact (aer_contact_derivative_add (real_curve_derivative_scale _ di)
  (real_curve_derivative_scale _ dr)).
Qed.

(** Source for [aer_fit_product_derivative]: blueprint
    eq:ce:inverse. Differentiate the product of a cut-off
    and a Fourier kernel. *)
Lemma aer_fit_product_derivative f g x y z :
  dc f x y -> dc g x z ->
  dc (fun t => f t*g t) x (y*g x+f x*z).
Proof.
move=> [fr fi] [gr gi]; split.
- have same : (fun t => re (f t*g t)) =
      (fun t => re (f t)*re (g t)-im (f t)*im (g t))
    by apply: funext=> t; rewrite re_mul.
  rewrite same (complex_re_add law) !re_mul.
  have swap : re y*re (g x)-im y*im (g x)+(re (f x)*re z-im (f x)*im z) =
      re y*re (g x)+re (f x)*re z-(im y*im (g x)+im (f x)*im z) by ring.
  rewrite swap; exact (has_real_curve_derivative_subtract
    (real_curve_derivative_product fr gr) (real_curve_derivative_product fi gi)).
have same : (fun t => im (f t*g t)) =
    (fun t => re (f t)*im (g t)+im (f t)*re (g t))
  by apply: funext=> t; rewrite im_mul.
rewrite same (complex_im_add law) !im_mul [X in D _ _ X]addrACA.
exact (aer_contact_derivative_add (real_curve_derivative_product fr gi)
  (real_curve_derivative_product fi gr)).
Qed.

(** Source for [aer_fit_phase_derivative]: blueprint
    eq:ce:inverse. The derivative of the kernel multiplies
    it by the imaginary frequency. *)
Theorem aer_fit_phase_derivative (a x : R) :
  dc (fun t => P (a*t)) x (emb a*(ii*P (a*x))).
Proof.
have slope := @scalar_slope_actual_derivative R a x.
split.
- have same : (fun t => re (P (a*t))) = (fun t => K (a*t))
    by apply: funext=> t; rewrite /P aer_fit_complex_real.
  rewrite same (complex_re_scale law) re_i_mul /P aer_fit_complex_imaginary.
  exact (real_curve_derivative_compose slope (real_cosine_derivative basic _)).
have same : (fun t => im (P (a*t))) = (fun t => S (a*t))
  by apply: funext=> t; rewrite /P aer_fit_complex_imaginary.
rewrite same (complex_im_scale law) im_i_mul /P aer_fit_complex_real.
exact (real_curve_derivative_compose slope (real_sine_derivative basic _)).
Qed.

(** Source for [aer_fit_phase_continuous]: blueprint
    eq:ce:inverse. Both coordinates of a kernel are continuous. *)
Lemma aer_fit_phase_continuous a :
  ct (fun t => P (a*t)).
Proof.
apply: aer_fit_derivative_continuous=> x; eexists.
exact (aer_fit_phase_derivative a x).
Qed.
End FitCurve.
