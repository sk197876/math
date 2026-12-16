(** OpenAI (2026), Lemma 7.1. The complex integral on an interval *)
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
  FitPhase FitCurve FitContinuous.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports.

Section FitIntegral.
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


(** Source for [aer_fit_integral]: blueprint eq:ce:inverse.
    Integrate the two coordinates separately. *)
Definition aer_fit_integral (f : R -> C) :=
  c (I (fun t => re (f t))) (I (fun t => im (f t))).
Local Notation J := aer_fit_integral.

(** Source for [aer_fit_integral_real]: blueprint eq:ce:inverse.
    The real part integrates separately. *)
Lemma aer_fit_integral_real f : re (J f) = I (fun t => re (f t)).
Proof. exact: aer_fit_complex_real. Qed.

(** Source for [aer_fit_integral_imaginary]: blueprint eq:ce:inverse.
    The imaginary part integrates separately. *)
Lemma aer_fit_integral_imaginary f : im (J f) = I (fun t => im (f t)).
Proof. exact: aer_fit_complex_imaginary. Qed.

Hypothesis ab : a <= b.
Local Notation act := (@aer_contact_interval_action R a b ab).
Local Notation plus := (@aer_contact_action_add R line _ _ _ act).
Local Notation diff := (@aer_contact_action_sub R line _ _ _ act).
Local Notation times := (@aer_contact_action_scale R line _ _ _ act).

(** Source for [aer_fit_integral_constant]: blueprint
    eq:ce:inverse. A constant integrates to its value times
    the length of the interval. *)
Lemma aer_fit_integral_constant z :
  J (fun _ => z) = emb (b-a)*z.
Proof.
have scalar (x : R) : I (fun _ => x) = (b-a)*x.
  have bd := @aer_contact_integral_order R a b x x (fun _ => x) ab
    (@aer_fit_scalar_constant R x) (fun _ _ => ltac:(by rewrite lexx)).
  by move/andP: bd=> [lo hi]; rewrite mulrC; apply/eqP; rewrite eq_le hi lo.
apply: coordinates_injective.
- by rewrite /J aer_fit_complex_real scalar (complex_re_scale law).
by rewrite /J aer_fit_complex_imaginary scalar (complex_im_scale law).
Qed.

(** Source for [aer_fit_integral_add]: blueprint eq:ce:inverse.
    Integrate a sum by coordinates. *)
Lemma aer_fit_integral_add f g :
  ct f -> ct g -> J (fun t => f t+g t) = J f+J g.
Proof.
move=> [fr fi] [gr gi]; apply: coordinates_injective.
- have same : (fun t => re (f t+g t)) = (fun t => re (f t)+re (g t))
    by apply: funext=> t; rewrite (complex_re_add law).
  by rewrite (complex_re_add law (J f) (J g)) !aer_fit_integral_real same (plus fr gr).
have same : (fun t => im (f t+g t)) = (fun t => im (f t)+im (g t))
  by apply: funext=> t; rewrite (complex_im_add law).
by rewrite (complex_im_add law (J f) (J g)) !aer_fit_integral_imaginary same (plus fi gi).
Qed.

(** Source for [aer_fit_integral_scale]: blueprint eq:ce:inverse.
    Pull a complex scalar through the integral. *)
Lemma aer_fit_integral_scale z f :
  ct f -> J (fun t => z*f t) = z*J f.
Proof.
move=> [fr fi]; apply: coordinates_injective.
- have same : (fun t => re (z*f t)) = (fun t => re z*re (f t)-im z*im (f t))
    by apply: funext=> t; rewrite re_mul.
  rewrite (re_mul z (J f)) !aer_fit_integral_real aer_fit_integral_imaginary same.
  rewrite (diff (aer_fit_scalar_product (@aer_fit_scalar_constant R _) fr)
    (aer_fit_scalar_product (@aer_fit_scalar_constant R _) fi)).
  by rewrite (times _ fr) (times _ fi).
have same : (fun t => im (z*f t)) = (fun t => re z*im (f t)+im z*re (f t))
  by apply: funext=> t; rewrite im_mul.
rewrite (im_mul z (J f)) !aer_fit_integral_imaginary aer_fit_integral_real same.
rewrite (plus (aer_fit_scalar_product (@aer_fit_scalar_constant R _) fi)
  (aer_fit_scalar_product (@aer_fit_scalar_constant R _) fr)).
by rewrite (times _ fr) (times _ fi).
Qed.

(** Source for [aer_fit_integral_difference]: blueprint
    eq:ce:inverse. The integral of a difference is the difference
    of the two integrals. *)
Lemma aer_fit_integral_difference f g :
  ct f -> ct g -> J (fun t => f t-g t) = J f-J g.
Proof.
move=> cf cg.
have same : (fun t => f t-g t) = (fun t => f t+(-1)*g t)
  by apply: funext=> t; rewrite mulN1r.
by rewrite same (aer_fit_integral_add cf
  (aer_fit_continuous_product (@aer_fit_continuous_constant R _) cg))
  (aer_fit_integral_scale _ cg) mulN1r.
Qed.

(** Source for [aer_fit_integral_bound]: blueprint eq:ce:inverse.
    A uniform bound on the integrand bounds the modulus of the
    integral by twice the length times that bound. *)
Lemma aer_fit_integral_bound f M :
  ct f -> 0 <= M ->
  (forall x, a <= x <= b -> N (f x) <= M) ->
  N (J f) <= 2*((b-a)*M).
Proof.
move=> [fr fi] mp bd.
rewrite mulr_natl mulr2n.
apply: le_trans (aer_fit_complex_bound _ _) _.
apply: lerD.
- apply: (@aer_contact_action_bound R line _ _ _ act _ M fr mp)=> t.
  rewrite /= in_itv=> hit; exact (le_trans (complex_modulus_real_part_bound _) (bd t hit)).
apply: (@aer_contact_action_bound R line _ _ _ act _ M fi mp)=> t.
rewrite /= in_itv=> hit; exact (le_trans (complex_modulus_imaginary_part_bound _) (bd t hit)).
Qed.

(** Source for [aer_fit_integral_primitive]: blueprint
    eq:ce:inverse. Integrate the derivative on a positive
    interval, as in the real fundamental theorem. *)
Theorem aer_fit_integral_primitive f F :
  0 < a -> ct f ->
  (forall t, a <= t <= b -> dc F t (f t)) ->
  J f = F b-F a.
Proof.
move=> ap [fr fi] der; apply: coordinates_injective.
- rewrite /J aer_fit_complex_real (complex_re_add law) re_neg.
  exact (@aer_contact_primitive_value R _ (fun t => re (F t)) a b ap ab fr
    (fun t hit => (der t hit).1)).
rewrite /J aer_fit_complex_imaginary (complex_im_add law) im_neg.
exact (@aer_contact_primitive_value R _ (fun t => im (F t)) a b ap ab fi
  (fun t hit => (der t hit).2)).
Qed.
End FitIntegral.
